import Mathlib.Computability.PartrecCode
import Sacks.Core

/-!
A real is computed by enumerating triples (input, output bit, finite oracle word).
We use both output bits. On a given oracle the supported outputs must be exactly the
graph of its answer function. This is the finite-oracle-transcript definition of
Turing reduction. The enumerator is the ordinary universal partial-recursive
evaluator in mathlib. The certificate includes a witness and the simulation time.
-/

set_option autoImplicit false
namespace Sacks

open Encodable Denumerable Nat.Partrec

abbrev Word := List Bool
abbrev Ticket := Nat × Bool × Word × Nat

def start (o : Bits) (n : Nat) : Word := (List.range n).map o
def fill (w : Word) : Bits := fun i => w.getD i false

@[simp] theorem start_length (o n) : (start o n).length = n := by simp [start]

theorem fill_at (w : Word) (i) (hi : i < w.length) : fill w i = w[i] := by
  simp [fill,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem start_at (o n i) (hi : i < n) : fill (start o n) i = o i := by
  rw [fill_at _ i (by simpa using hi)]
  simp [start]

theorem start_eq {o z : Bits} {n} (h : Agree n o z) : start o n = start z n := by
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem start_fill (w : Word) : start (fill w) w.length = w := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [start,fill_at w i hi]

theorem start_le {o : Bits} {m n : Nat} (le : m ≤ n) :
    start (fill (start o n)) m = start o m :=
  start_eq (fun i hi => start_at o n i (Nat.lt_of_lt_of_le hi le))

def raw (e n : Nat) (b : Bool) (w : Word) (k : Nat) : Bool :=
  decide (Code.evaln k.unpair.2 (ofNat Code e) (encode (n,b,w,k.unpair.1)) =
    some (encode (some true)))

theorem raw_prim : Primrec (fun p : Nat × Ticket =>
    raw p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold raw
  exact Primrec.eq.decide.comp
    (Code.primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.unpair.comp
         (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))).pair
        ((Primrec.ofNat Code).comp Primrec.fst)).pair
      (Primrec.encode.comp ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (Primrec.fst.comp (Primrec.unpair.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))))))
     (Primrec.const _)

theorem compile {P : Ticket → Bool} (hp : Primrec P) :
    ∃ e : Nat, ∀ n b w,
      (∃ k, raw e n b w k = true) ↔ ∃ k, P (n,b,w,k) = true := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (f := fun n => encode ((decode (α:=Ticket) n).map P)) hp)
  refine ⟨encode c,fun n b w => ?_⟩
  have aux (v : Nat) : (∃ t, raw (encode c) n b w (Nat.pair v t) = true) ↔
      P (n,b,w,v) = true := by
    simp only [raw,Nat.unpair_pair,ofNat_encode,decide_eq_true_eq]
    change (∃ t, encode (some true) ∈ Code.evaln t c (encode (n,b,w,v))) ↔ _
    rw [← Code.evaln_complete,hc]
    simp
    cases P (n,b,w,v) <;> decide
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k.unpair.1,(aux _).mp ⟨k.unpair.2,by simpa using h⟩⟩
  · rintro ⟨v,h⟩
    obtain ⟨t,ht⟩ := (aux v).mpr h
    exact ⟨_,ht⟩

/-- Prefix version of ordinary Turing reduction. -/
def TR (x y : Bits) : Prop :=
  ∃ e : Nat, ∀ n b, (∃ l k, raw e n b (start y l) k = true) ↔ x n = b

/-- Run one of the tests at each stage. Any triple is eventually tried. -/
def ask (o : Bits) (e m t : Nat) : Option Nat :=
  let w := start o t.unpair.1
  let k := t.unpair.2
  if raw e m false w k then some 0 else
    if raw e m true w k then some 1 else none

def simulate (o : Bits) (e m t : Nat) : Option Nat :=
  Nat.rec none (fun j acc => acc <|> ask o e m j) t

theorem sim_use (x y : Bits) {t : Nat} (h : Agree t x y) (e m : Nat) :
    simulate x e m t = simulate y e m t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' := h.down (Nat.le_succ t)
    have eq : ask x e m t = ask y e m t := by
      simp only [ask,start_eq (h'.down (Nat.unpair_left_le t))]
    change (simulate x e m t <|> ask x e m t) = (simulate y e m t <|> ask y e m t)
    rw [ih h',eq]

def enumeration : Machine where
  run := simulate
  uses _ H := ⟨H,fun x y h e m _ _ _ le => sim_use x y (h.down le) e m⟩

theorem persistent : enumeration.Persistent := by
  intro o e m t u a le
  change simulate o e m t = some a → simulate o e m u = some a
  induction le with
  | refl => exact id
  | @step j _ ih =>
    intro h
    change (simulate o e m j <|> ask o e m j) = some a
    rw [ih h]
    rfl

theorem sim_source (o : Bits) (e m t a : Nat)
    (h : simulate o e m t = some a) :
    ∃ l k b, raw e m b (start o l) k = true ∧ b.toNat = a := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    change (simulate o e m t <|> ask o e m t) = some a at h
    cases h0 : simulate o e m t with
    | some v =>
      rw [h0] at h
      exact ih (h0.trans h)
    | none =>
      rw [h0] at h
      change ask o e m t = some a at h
      simp only [ask] at h
      split at h
      · rename_i h1
        exact ⟨_,_,false,h1,Option.some.inj h⟩
      split at h
      · rename_i h1
        exact ⟨_,_,true,h1,Option.some.inj h⟩
      contradiction

theorem sim_halts {o : Bits} {e m l k : Nat} {b : Bool}
    (h : raw e m b (start o l) k = true) :
    ∃ a, simulate o e m (Nat.pair l k + 1) = some a := by
  change ∃ a, (simulate o e m (Nat.pair l k) <|> ask o e m (Nat.pair l k)) = some a
  cases h1 : simulate o e m (Nat.pair l k) with
  | some v => exact ⟨v,rfl⟩
  | none =>
    change ∃ a, ask o e m (Nat.pair l k) = some a
    simp only [ask,Nat.unpair_pair]
    cases b
    · exact ⟨0,if_pos h⟩
    · split
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩

end Sacks
