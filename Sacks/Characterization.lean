import Sacks.Interpretation
import Sacks.HeightSentence

/-!
# Additional checks on the interpretation

We compare the statement with a presentation by ordinary subsets of ℕ,
with the fixed-size formulation, and with the analogous statement about
a height-three counterexample.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Cardinal Classical
open scoped Computability

/-- The characteristic function as a total oracle, with outputs 0 and 1. -/
def oracle (A : Set ℕ) : ℕ →. ℕ := fun n => Part.some (if n ∈ A then 1 else 0)

theorem oracle_bits (A : Set ℕ) : oracle A = binary (fun n => decide (n ∈ A)) := by
  funext n
  by_cases h : n ∈ A
  · simp only [oracle,h,if_true,binary,decide_true]; rfl
  · simp only [oracle,h,if_false,binary,decide_false]; rfl

theorem oracle_set (x : Bits) : oracle {n | x n = true} = binary x := by
  rw [oracle_bits]
  congr 1
  funext n
  simp

theorem degree_order (x y : Bits) :
    deg x ≤ deg y ↔ TuringReducible (binary x) (binary y) :=
  (deg_le x y).trans (TR_iff_turingReducible x y)

theorem by_sets (P : Type) [PartialOrder P] :
    Nonempty (P ↪o Degrees) ↔ ∃ f : P → Set ℕ, ∀ x y,
      x ≤ y ↔ TuringReducible (oracle (f x)) (oracle (f y)) := by
  constructor
  · rintro ⟨e⟩
    have rep (x : P) : ∃ u, deg u = e x := by
      obtain ⟨u,h⟩ := (e x).property
      exact ⟨u,Subtype.ext h⟩
    choose r h using rep
    refine ⟨fun x => {n | r x n = true},fun x y => ?_⟩
    dsimp only
    rw [oracle_set,oracle_set,← degree_order,h,h]
    exact e.le_iff_le.symm
  · rintro ⟨f,h⟩
    refine ⟨OrderEmbedding.ofMapLEIff (fun x => deg (fun n => decide (n ∈ f x))) ?_⟩
    intro x y
    simpa only [degree_order,oracle_bits] using (h x y).symm

def bySubsets : Prop :=
  ∀ (P : Type) [PartialOrder P], #P ≤ 2 ^ ℵ₀ → (∀ x : P, (Set.Iic x).Countable) →
    ∃ f : P → Set ℕ, ∀ x y, x ≤ y ↔ TuringReducible (oracle (f x)) (oracle (f y))

theorem question_by_subsets : question ↔ bySubsets :=
  ⟨fun h P _ b c => (by_sets P).mp (h P b c),fun h P _ b c => (by_sets P).mpr (h P b c)⟩

def exactSize : Prop :=
  ∀ (P : Type) [PartialOrder P], #P = 2 ^ ℵ₀ → (∀ x : P, (Set.Iic x).Countable) →
    Nonempty (P ↪o Degrees)

def hasHeightThree (P : Type) [PartialOrder P] : Prop :=
  (∃ x y z : P, x < y ∧ y < z) ∧ ¬ ∃ x y z w : P, x < y ∧ y < z ∧ z < w

def hasCounterexample : Prop :=
  ∃ (P : Type) (_ : PartialOrder P), #P = 2 ^ ℵ₀ ∧ (∀ x : P, (Set.Iic x).Countable) ∧
    hasHeightThree P ∧ ¬ Nonempty (P ↪o Degrees)

namespace Standard
variable (R : RelB Prop)

abbrev asPartial (h : ⊤ ≤ hypothesis R) : PartialOrder X where
  lt x y := (⊤ ≤ R x y) ∧ ¬(⊤ ≤ R y x)
  le x y := ⊤ ≤ R x y
  le_refl := order_refl h
  le_trans _ _ _ := order_trans h
  le_antisymm _ _ a b := eq_name (order_anti h a b)

theorem asCountable (h : ⊤ ≤ hypothesis R) (x : X) :
    (@Set.Iic X (asPartial R h).toPreorder x).Countable := by
  obtain ⟨s,v⟩ := take (order_countable h x)
  apply (Set.countable_range (row s)).mono
  intro y hy
  obtain ⟨i,g⟩ := take (covered (y:=y) v hy)
  exact ⟨i,(eq_name g).symm⟩

variable {P : Type} [PartialOrder P] (e : P ≃ X)
  (h : ∀ x y, x ≤ y ↔ ⊤ ≤ R (e x) (e y))

include h

theorem embed_iff : Nonempty (P ↪o Degrees) ↔ (⊤ ≤ ⨆ G, realizes R G) := by
  constructor
  · rintro ⟨f⟩
    have repr (x : X) : ∃ a, deg a = f (e.symm x) := by
      obtain ⟨a,v⟩ := (f (e.symm x)).property
      exact ⟨a,Subtype.ext v⟩
    choose a ha using repr
    have cmp (x y : X) : ⊤ ≤ (R x y ↔ᵇ (fixed (a x) ≤ᵀᵇ fixed (a y))) := by
      apply iff_intro
      intro q _ qn
      rw [nonzero qn,← as_degree,bits_fixed,bits_fixed,ha,ha,f.le_iff_le,h,
        e.apply_symm_apply,e.apply_symm_apply]
    let E : Embedding ⊤ R := ⟨fun x => fixed (a x),cmp⟩
    exact le_iSup_of_le E.graph E.graph_ok
  · intro w
    obtain ⟨G,g⟩ := take w
    obtain ⟨F⟩ := select_embedding g
    refine ⟨OrderEmbedding.ofMapLEIff (fun x => deg (bits (F.f (e x)))) ?_⟩
    intro x y
    dsimp only
    rw [as_degree,← F.compare le_rfl,h]

theorem strict_iff (x y : P) : (⊤ ≤ strict R (e x) (e y)) ↔ x < y := by
  rw [lt_iff_le_and_ne,h,strict,le_inf_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro g rfl
    exact impossible top_ne_bot (same_refl _) g
  intro ne
  exact notB_intro fun _ _ n a => ne (e.injective (eq_name ((nonzero n) ▸ a)))

theorem height_iff : (⊤ ≤ heightThree R) ↔ hasHeightThree P := by
  have three' : (⊤ ≤ three R) ↔ ∃ x y z : P, x < y ∧ y < z := by
    constructor
    · intro a
      obtain ⟨x,a⟩ := take a
      obtain ⟨y,a⟩ := take a
      obtain ⟨z,a⟩ := take a
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      obtain ⟨z,rfl⟩ := e.surjective z
      exact ⟨x,y,z,(strict_iff R e h _ _).mp (a.trans inf_le_left),
        (strict_iff R e h _ _).mp (a.trans inf_le_right)⟩
    rintro ⟨x,y,z,a,b⟩
    exact le_iSup_of_le (e x) (le_iSup_of_le (e y) (le_iSup_of_le (e z) (le_inf
      ((strict_iff R e h _ _).mpr a) ((strict_iff R e h _ _).mpr b))))
  have four' : (⊤ ≤ four R) ↔ ∃ x y z w : P, x < y ∧ y < z ∧ z < w := by
    constructor
    · intro a
      obtain ⟨x,a⟩ := take a
      obtain ⟨y,a⟩ := take a
      obtain ⟨z,a⟩ := take a
      obtain ⟨w,a⟩ := take a
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      obtain ⟨z,rfl⟩ := e.surjective z
      obtain ⟨w,rfl⟩ := e.surjective w
      exact ⟨x,y,z,w,(strict_iff R e h _ _).mp (a.trans inf_le_left),
        (strict_iff R e h _ _).mp (a.trans (inf_le_right.trans inf_le_left)),
        (strict_iff R e h _ _).mp (a.trans (inf_le_right.trans inf_le_right))⟩
    rintro ⟨x,y,z,w,a,b,c⟩
    exact le_iSup_of_le (e x) (le_iSup_of_le (e y) (le_iSup_of_le (e z)
      (le_iSup_of_le (e w) (le_inf ((strict_iff R e h _ _).mpr a) (le_inf
        ((strict_iff R e h _ _).mpr b) ((strict_iff R e h _ _).mpr c))))))
  rw [heightThree,le_inf_iff,three',hasHeightThree,← four']
  simp

end Standard

open Standard

theorem question_exact_size : question ↔ exactSize := by
  refine ⟨fun h P _ b => h P b.le,fun h => read ?_⟩
  apply le_iInf
  intro R
  apply imp_intro
  intro p _ n r
  rw [nonzero n] at r ⊢
  letI := asPartial R r
  exact (embed_iff R (Equiv.refl X) (fun _ _ => Iff.rfl)).mp (h X size (asCountable R r))

open Fol bSet
open scoped Flypitch
local instance : NontrivialCompleteBooleanAlgebra Prop := ⟨bot_lt_top⟩

theorem Pure.counterexample_interpretation :
    (⊤ ⊩[Pure.U Prop] Pure.counterexample) ↔ hasCounterexample := by
  rw [forced_in,Pure.counterexample,Pure.translate_value,Syntax.badOrder_val]
  constructor
  · intro g
    obtain ⟨R,h⟩ := take g
    have a := h.trans inf_le_left
    letI := asPartial R a
    refine ⟨X,inferInstance,size,asCountable R a,
      (height_iff R (Equiv.refl X) (fun _ _ => Iff.rfl)).mp
        (h.trans (inf_le_right.trans inf_le_left)),?_⟩
    exact fun f => impossible top_ne_bot
      ((embed_iff R (Equiv.refl X) (fun _ _ => Iff.rfl)).mp f)
      (h.trans (inf_le_right.trans inf_le_right))
  rintro ⟨P,i,c,k,t,g⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (c.trans size.symm)
  let R := rel (pad e.toEmbedding)
  have a (x y : P) : x ≤ y ↔ ⊤ ≤ R (e x) (e y) := by
    change x ≤ y ↔ ⊤ ≤ pad e.toEmbedding (e.toEmbedding x) (e.toEmbedding y)
    rw [inside]
    simp
  refine le_iSup_of_le R (le_inf (padded e.toEmbedding k) (le_inf
    ((height_iff R e a).mpr t) (notB_intro fun p _ n v => ?_)))
  rw [nonzero n] at v
  exact g ((embed_iff R e a).mpr v)

end Sacks
