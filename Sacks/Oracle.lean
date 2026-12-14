import Mathlib.Computability.TuringDegree
import Sacks.Primitive

/-!
# Finite-transcript reductions and mathlib oracle recursion

This file proves the direction from the reduction used inside the sentence
to mathlib's Turing reducibility. Only the total binary oracles in mathlib's
larger space of partial functions represent reals.
-/
set_option autoImplicit false
namespace Sacks
open Encodable
open scoped Computability

/-- A binary sequence, as a total mathlib oracle. The two codes are 0 and 1. -/
def binary (y : Bits) : ℕ →. ℕ := fun n => Part.some (encode (y n))

namespace Oracle

def word (n : Nat) : Word := (decode n).getD []
def bit (n : Nat) : Bool := decide (n = 1)

@[simp] theorem word_eq (w : Word) : word (encode w) = w := by simp [word]
@[simp] theorem bit_eq (b : Bool) : bit (encode b) = b := by cases b <;> decide

theorem word_pr : Primrec word := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
theorem bit_pr : Primrec bit := Primrec.eq.decide.comp Primrec.id (Primrec.const _)

/-- Short notation for a total natural-number routine recursive in the oracle. -/
def Total (y : Bits) (f : Nat → Nat) : Prop :=
  Nat.RecursiveIn {binary y} (fun n => Part.some (f n))

variable {y : Bits} {f g : Nat → Nat}

theorem pr (hf : Primrec f) : Total y f :=
  (Primrec.nat_iff.mp hf).recursiveIn

theorem Total.comp (hf : Total y f) (hg : Total y g) : Total y (fun i => f (g i)) :=
  Nat.RecursiveIn.of_eq (.comp hf hg) (fun _ => by simp)

theorem Total.pair (hf : Total y f) (hg : Total y g) :
    Total y (fun i => Nat.pair (f i) (g i)) :=
  Nat.RecursiveIn.of_eq (.pair hf hg) (fun _ => by simp [Seq.seq])

theorem Total.both {v : Nat → Nat → Nat} (hv : Primrec₂ v)
    (hf : Total y f) (hg : Total y g) : Total y (fun i => v (f i) (g i)) := by
  have a : Total y (Nat.unpaired v) := pr (Primrec₂.unpaired.mpr hv)
  simpa only [Nat.unpaired,Nat.unpair_pair] using a.comp (hf.pair hg)

theorem left : Total y (fun i => i.unpair.1) := pr (Primrec.fst.comp Primrec.unpair)
theorem right : Total y (fun i => i.unpair.2) := pr (Primrec.snd.comp Primrec.unpair)
theorem ask : Total y (fun i => encode (y i)) :=
  Nat.RecursiveIn.oracle _ (Set.mem_singleton _)

/-- Read exactly the first k oracle answers and form their list code. -/
theorem prefixes (y : Bits) : Total y (fun n => encode (start y n)) := by
  let ext (w b : Nat) := encode (word w ++ [bit b])
  have pe : Primrec₂ ext := Primrec₂.mk (Primrec.encode.comp (Primrec.list_append.comp
    (word_pr.comp Primrec.fst) (Primrec.list_cons.comp (bit_pr.comp Primrec.snd) (Primrec.const []))))
  let step (k : Nat) := ext k.unpair.2.unpair.2 (encode (y k.unpair.2.unpair.1))
  have hs : Total y step := Total.both pe (right.comp right) (ask.comp (left.comp right))
  have init : Total y (fun _ => encode ([] : Word)) := pr (Primrec.const _)
  have recu := Nat.RecursiveIn.prec init hs
  have arg : Total y (fun n => Nat.pair 0 n) := pr (pairPR.comp (Primrec.const _) Primrec.id)
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp recu arg)
  intro n
  simp only [Part.bind_eq_bind,Part.bind_some,Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih =>
    change Part.bind (Nat.rec (Part.some (encode ([] : Word)))
      (fun j IH => IH.bind fun i => Part.some (step (Nat.pair 0 (Nat.pair j i)))) n)
      (fun i => Part.some (step (Nat.pair 0 (Nat.pair n i)))) = _
    rw [ih,Part.bind_some]
    simp only [step,Nat.unpair_pair,ext,word_eq,bit_eq]
    simp [start,List.range_succ]

def ok (e : Nat) (y : Bits) (n t : Nat) : Bool :=
  raw e n (bit t.unpair.1) (start y t.unpair.2.unpair.1) t.unpair.2.unpair.2

theorem search (y : Bits) (e : Nat) :
    Nat.RecursiveIn {binary y} (fun n => Nat.rfind fun t => Part.some (ok e y n t)) := by
  let fn (z w : Nat) := if raw e z.unpair.1 (bit z.unpair.2.unpair.1) (word w)
    z.unpair.2.unpair.2.unpair.2 then 0 else 1
  have u : Primrec (fun x : Nat × Nat => x.1.unpair.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
  have v : Primrec₂ fn := Primrec₂.mk (pr_if
    (pr_raw (Primrec.const e) (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
      (bit_pr.comp (Primrec.fst.comp u)) (word_pr.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp u))))
    (Primrec.const _) (Primrec.const _))
  have h : Total y (fun z => fn z (encode (start y z.unpair.2.unpair.2.unpair.1))) :=
    Total.both v (pr Primrec.id) ((prefixes y).comp (left.comp (right.comp right)))
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.rfind h)
  intro n
  apply congrArg Nat.rfind
  funext t
  simp only [Nat.unpair_pair,fn,word_eq,Part.map_eq_map,Part.map_some,ok]
  split <;> simp_all only [decide_true,Bool.not_eq_true]
  rfl

theorem to_mathlib {x y : Bits} (h : TR x y) : binary x ≤ᵀ binary y := by
  obtain ⟨e,he⟩ := h
  have v : Total y (fun t => encode (bit t.unpair.1)) :=
    pr (Primrec.encode.comp (bit_pr.comp (Primrec.fst.comp Primrec.unpair)))
  apply RecursiveIn.iff_nat.mpr
  apply Nat.RecursiveIn.of_eq (Nat.RecursiveIn.comp v (search y e))
  intro n
  obtain ⟨l,k,hk⟩ := (he n (x n)).mpr rfl
  have ok' : ok e y n (Nat.pair (encode (x n)) (Nat.pair l k)) = true := by
    simp only [ok,Nat.unpair_pair,bit_eq,hk]
  obtain ⟨t,ht,_⟩ := Nat.rfind_min' (p:=ok e y n) ok'
  have bit' : x n = bit t.unpair.1 :=
    (he _ _).mp ⟨t.unpair.2.unpair.1,t.unpair.2.unpair.2,(Part.mem_some_iff.mp (Nat.rfind_spec ht)).symm⟩
  change (Nat.rfind (↑(ok e y n) : Nat →. Bool)).bind _ = _
  rw [Part.eq_some_iff.mpr ht,Part.bind_some,binary,bit']

end Oracle
end Sacks
