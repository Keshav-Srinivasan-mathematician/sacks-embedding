import Sacks.Oracle

/-!
# Every oracle reduction has finite positive evidence

Run the relative recursion with a finite partial oracle, diverging if it
looks beyond the supplied word. By induction on mathlib's recursion scheme
we get one uniformly partial recursive simulation. Every finite answer
is sound, and every actual answer persists on all sufficiently long words.
-/
set_option autoImplicit false
namespace Sacks.Oracle
open Encodable
open scoped Computability

structure Tracks {α : Type} (x : Part α) (f : Nat → Part α) : Prop where
  sound : ∀ n a, a ∈ f n → a ∈ x
  complete : ∀ a, a ∈ x → ∃ N, ∀ n ≥ N, a ∈ f n

namespace Tracks
variable {α β : Type} {x : Part α} {f : Nat → Part α}
theorem const (x : Part α) : Tracks x (fun _ => x) :=
  ⟨fun _ _ => id,fun _ a => ⟨0,fun _ _ => a⟩⟩

theorem bind {y : α → Part β} {g : Nat → α → Part β} (h : Tracks x f)
    (k : ∀ i, Tracks (y i) (fun n => g n i)) :
    Tracks (x.bind y) (fun n => (f n).bind (g n)) := by
  constructor
  · intro n a u
    obtain ⟨b,t,w⟩ := Part.mem_bind_iff.mp u
    exact Part.mem_bind_iff.mpr ⟨b,h.sound _ _ t,(k b).sound n _ w⟩
  · intro a u
    obtain ⟨b,t,w⟩ := Part.mem_bind_iff.mp u
    obtain ⟨m,e⟩ := h.complete b t
    obtain ⟨l,d⟩ := (k b).complete _ w
    exact ⟨max m l,fun n v => Part.mem_bind_iff.mpr
      ⟨b,e n ((le_max_left ..).trans v),d n ((le_max_right ..).trans v)⟩⟩

theorem map (h : Tracks x f) (g : α → β) :
    Tracks (x.map g) (fun n => (f n).map g) := by
  simpa only [Part.bind_some_eq_map] using h.bind
    (g:=fun _ i => Part.some (g i)) (y:=fun i => Part.some (g i))
    (fun i => const _)

theorem pair {y : Part Nat} {g : Nat → Part Nat} {x : Part Nat} {f : Nat → Part Nat}
    (h : Tracks x f) (k : Tracks y g) :
    Tracks (Nat.pair <$> x <*> y) (fun n => Nat.pair <$> f n <*> g n) := by
  simp only [Seq.seq,Part.map_eq_map,Part.bind_map]
  exact h.bind (fun i => k.map (Nat.pair i))

theorem find {p : Nat → Part Bool} {q : Nat → Nat → Part Bool}
    (h : ∀ i, Tracks (p i) (fun n => q n i)) :
    Tracks (Nat.rfind p) (fun n => Nat.rfind (q n)) := by
  constructor
  · intro n a u
    exact Nat.mem_rfind.mpr ⟨(h a).sound n _ (Nat.rfind_spec u),
      fun {j} l => (h j).sound n _ (Nat.rfind_min u l)⟩
  · intro a u
    obtain ⟨k,t⟩ := (h a).complete _ (Nat.rfind_spec u)
    have before (j : Nat) : ∃ l, j < a → ∀ n ≥ l, false ∈ q n j := by
      by_cases e : j < a
      · obtain ⟨l,d⟩ := (h j).complete _ (Nat.rfind_min u e)
        exact ⟨l,fun _ => d⟩
      exact ⟨0,fun w => (e w).elim⟩
    choose l d using before
    obtain ⟨m,r⟩ := prefix_bound l a
    exact ⟨max k m, fun n v => Nat.mem_rfind.mpr ⟨t n ((le_max_left ..).trans v),
      fun {j} z => d j z n ((r j z).trans ((le_max_right ..).trans v))⟩⟩

end Tracks

/-- The unsupported case really diverges, rather than returning a default bit. -/
def finite (w : Word) (n : Nat) : Part Nat := Part.ofOption (w[n]?.map encode)

theorem finite_pr : Partrec₂ finite :=
  Computable.ofOption (Primrec.option_map (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec₂.mk (Primrec.encode.comp Primrec.snd))).to_comp

theorem finite_tracks (y : Bits) (i : Nat) :
    Tracks (binary y i) (fun n => finite (start y n) i) := by
  have eq (n) (h : i < n) : finite (start y n) i = binary y i := by
    simp [finite,start,h,binary]
  constructor
  · intro n a t
    by_cases h : i < n
    · rw [← eq n h]; exact t
    · simp [finite,List.getElem?_eq_none (show (start y n).length ≤ i by simpa using not_lt.mp h)] at t
  · exact fun a t => ⟨i+1,fun n l => by rw [eq n l]; exact t⟩

def Supported (y : Bits) (f : Nat →. Nat) : Prop :=
  ∃ F : Word → Nat →. Nat, Partrec₂ F ∧ ∀ i, Tracks (f i) (fun n => F (start y n) i)

theorem absolute {f : Nat →. Nat} (y : Bits) (h : Nat.Partrec f) : Supported y f :=
  ⟨fun _ => f,(Partrec.nat_iff.mpr h).comp Computable.snd,fun _ => Tracks.const _⟩

open Computable in
theorem support {y : Bits} {f : Nat →. Nat} (h : Nat.RecursiveIn {binary y} f) :
    Supported y f := by
  induction h with
  | zero => exact absolute _ .zero
  | succ => exact absolute _ .succ
  | left => exact absolute _ .left
  | right => exact absolute _ .right
  | oracle g hg =>
    obtain rfl := Set.mem_singleton_iff.mp hg
    exact ⟨finite,finite_pr,finite_tracks y⟩
  | @pair f g _ _ ih ik =>
    obtain ⟨u,pu,tu⟩ := ih
    obtain ⟨v,pv,tv⟩ := ik
    refine ⟨fun w i => Nat.pair <$> u w i <*> v w i,?_,fun i => (tu i).pair (tv i)⟩
    unfold Partrec₂
    simp only [Seq.seq,Part.map_eq_map,Part.bind_map]
    exact Partrec.bind pu ((pv.comp (fst.comp fst) (snd.comp fst)).map
      (Computable₂.mk (pairPR.to_comp.comp (snd.comp fst) snd)))
  | comp _ _ ih ik =>
    obtain ⟨u,pu,tu⟩ := ih
    obtain ⟨v,pv,tv⟩ := ik
    exact ⟨fun w i => (v w i).bind (u w),Partrec.bind pv (pu.comp (fst.comp fst) snd),
      fun i => (tv i).bind tu⟩
  | @prec f g _ _ ih ik =>
    obtain ⟨u,pu,tu⟩ := ih
    obtain ⟨v,pv,tv⟩ := ik
    let G (w : Word) (a n : Nat) : Part Nat := Nat.rec (motive:=fun _ => Part Nat) (u w a)
      (fun j h => h.bind fun i => v w (Nat.pair a (Nat.pair j i))) n
    refine ⟨fun w p => G w p.unpair.1 p.unpair.2,?_,?_⟩
    · have up : Computable (fun z : Word × Nat => z.2.unpair) := unpair.comp snd
      refine Partrec.nat_rec (h:=fun a ji => v a.1 (Nat.pair a.2.unpair.1 (Nat.pair ji.1 ji.2)))
        (snd.comp up) (pu.comp fst (fst.comp up)) ?_
      exact pv.comp (fst.comp fst) (pairPR.to_comp.comp ((fst.comp up).comp fst)
        (pairPR.to_comp.comp (fst.comp snd) (snd.comp snd)))
    · intro p
      dsimp only
      cases p.unpair with
      | mk a n =>
        induction n with
        | zero => exact tu a
        | succ n ih => exact ih.bind (fun i => tv (Nat.pair a (Nat.pair n i)))
  | @rfind f _ ih =>
    obtain ⟨u,pu,tu⟩ := ih
    refine ⟨fun w a => Nat.rfind fun n => (fun m => decide (m = 0)) <$> u w (Nat.pair a n),
      ?_,fun a => Tracks.find (fun i => (tu _).map _)⟩
    refine Partrec.rfind ?_
    exact (pu.comp (fst.comp fst) (pairPR.to_comp.comp (snd.comp fst) snd)).map
      (Computable₂.mk (Primrec.eq.decide.comp Primrec.snd (Primrec.const _)).to_comp)

/-- A uniform simulation on finite data is enumerable by the same
primitive test used in the first-order formula. -/
theorem of_mathlib {x y : Bits} (h : binary x ≤ᵀ binary y) : TR x y := by
  obtain ⟨u,pu,tu⟩ := support (RecursiveIn.iff_nat.mp h)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (show Nat.Partrec
    (fun m => Part.bind (Part.ofOption (decode (α:=Word × Nat) m)) fun z => (u z.1 z.2).map encode) from pu)
  let test (z : Ticket) := decide (Nat.Partrec.Code.evaln z.2.2.2 c
    (encode (z.2.2.1,z.1)) = some (encode z.2.1))
  have pr : Primrec test := Primrec.eq.decide.comp (Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const c)).pair
      (Primrec.encode.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
        Primrec.fst)))) (Primrec.option_some.comp (Primrec.encode.comp
          (Primrec.fst.comp Primrec.snd)))
  have cert (n : Nat) (b : Bool) (w : Word) :
      (∃ k, test (n,b,w,k) = true) ↔ encode b ∈ u w n := by
    simp only [test,decide_eq_true_eq]
    change (∃ k, encode b ∈ Nat.Partrec.Code.evaln k c (encode (w,n))) ↔ _
    rw [← Nat.Partrec.Code.evaln_complete,hc]
    simp
  obtain ⟨e,he⟩ := compile pr
  refine ⟨e,fun n b => ?_⟩
  constructor
  · rintro ⟨l,k,t⟩
    have a := (cert n b _).mp ((he _ _ _).mp ⟨k,t⟩)
    exact (encode_injective (Part.mem_some_iff.mp ((tu n).sound l _ a))).symm
  · intro t
    obtain ⟨l,g⟩ := (tu n).complete (encode b) (by rw [← t]; exact Part.mem_some _)
    exact ⟨l,(he _ _ _).mpr ((cert _ _ _).mpr (g _ le_rfl))⟩

end Sacks.Oracle

open scoped Computability in
theorem Sacks.TR_iff_turingReducible (x y : Sacks.Bits) :
    Sacks.TR x y ↔ Sacks.binary x ≤ᵀ Sacks.binary y :=
  ⟨Sacks.Oracle.to_mathlib,Sacks.Oracle.of_mathlib⟩
