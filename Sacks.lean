import Sacks.Characterization
import Sacks.AlephOne
import Sacks.TraceFamily
import Sacks.ReadingCodes

/-!
# Sacks's embedding conjecture
* `Sacks.question` uses mathlib Turing degrees of total binary oracles,
  countable principal ideals and order embeddings.
* `Sacks.Pure.conjecture` is a closed first-order sentence. The only
  nonlogical symbol in its language is membership.
* `Sacks.Pure.ZFC` specifies first-order ZFC in that language.
* `Sacks.sacks_embedding` collects the interpretation check, syntactic
  independence, and the two consistency results.
* `Sacks.flypitch` gives the same conclusions for Flypitch's own theory
  and the sentence in its extended language.
* `Sacks.Pure.sets` restates the same interpretation with characteristic
  functions of subsets of ℕ and mathlib's TuringReducible.
* `Sacks.Pure.exact_size` uses size equal to the continuum.
* `Sacks.aleph_one` and `Sacks.of_CH` are the ordinary positive results.
* `Sacks.Pure.counterexample_independence` concerns a height-three
  counterexample with the entire power set of ω as domain.
* `Sacks.Matching.thirteen_sets` is the finite-join theorem for families
  indexed by countable subsets in the product model.
* `Sacks.Codes.size_of_CH` verifies the manuscript's cardinal calculation
  for the product over a CH ground universe.

Lean is the metatheory. The first-order theories and proofs are objects of it.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Fol bSet
open scoped Flypitch
local instance : NontrivialCompleteBooleanAlgebra Prop := ⟨bot_lt_top⟩

theorem Domain.interpretation : (⊤ ⊩[V Prop] Domain.sentence) ↔ question := by
  rw [forced_in,Domain.equivalent]
  exact Sacks.interpretation

/-- Both directions, with the usual external interpretation of the very
same sentence, and no hypotheses. -/
theorem flypitch :
    ((⊤ ⊩[V Prop] Domain.sentence) ↔
      ∀ (P : Type) [PartialOrder P], Cardinal.mk P ≤ 2 ^ Cardinal.aleph0 →
        (∀ x : P, (Set.Iic x).Countable) → Nonempty (P ↪o Degrees)) ∧
    ((¬ (ZFC ⊢ₛ' Domain.sentence)) ∧
      (¬ (ZFC ⊢ₛ' (bd_not Domain.sentence : Fol.sentence L_ZFC)))) ∧
    (SentTheory.is_consistent (insert Domain.sentence ZFC) ∧
      SentTheory.is_consistent (insert (bd_not Domain.sentence : Fol.sentence L_ZFC) ZFC)) :=
  ⟨Domain.interpretation,Domain.independence,Domain.consistency⟩

theorem Pure.interpretation : (⊤ ⊩[Pure.U Prop] Pure.conjecture) ↔ question := by
  rw [forced_in,Pure.conjecture,Pure.translate_value]
  exact Domain.interpretation

/-- The ordinary interpretation, independence and two consistency statements
for one sentence in the pure language. There are no hypotheses. -/
theorem sacks_embedding :
    ((⊤ ⊩[Pure.U Prop] Pure.conjecture) ↔
      ∀ (P : Type) [PartialOrder P], Cardinal.mk P ≤ 2 ^ Cardinal.aleph0 →
        (∀ x : P, (Set.Iic x).Countable) → Nonempty (P ↪o Degrees)) ∧
    ((¬ (Pure.ZFC ⊢ₛ' Pure.conjecture)) ∧
      (¬ (Pure.ZFC ⊢ₛ' (bd_not Pure.conjecture : Fol.sentence Pure.L)))) ∧
    (SentTheory.is_consistent (insert Pure.conjecture Pure.ZFC) ∧
      SentTheory.is_consistent (insert (bd_not Pure.conjecture : Fol.sentence Pure.L) Pure.ZFC)) :=
  ⟨Pure.interpretation,Pure.independence,Pure.consistency⟩

open Cardinal

theorem Pure.sets : (⊤ ⊩[Pure.U Prop] Pure.conjecture) ↔
    ∀ (P : Type) [PartialOrder P], #P ≤ 2 ^ ℵ₀ → (∀ x : P, (Set.Iic x).Countable) →
      ∃ f : P → Set ℕ, ∀ x y, x ≤ y ↔ TuringReducible (oracle (f x)) (oracle (f y)) :=
  Pure.interpretation.trans question_by_subsets

theorem Pure.exact_size : (⊤ ⊩[Pure.U Prop] Pure.conjecture) ↔ exactSize :=
  Pure.interpretation.trans question_exact_size

/-- The ordinary embedding theorem up to and including cardinality ℵ₁. -/
theorem aleph_one {P : Type} [PartialOrder P] (size : #P ≤ ℵ_ 1)
    (ct : ∀ x : P, (Set.Iic x).Countable) : Nonempty (P ↪o Degrees) := by
  obtain ⟨a,h⟩ := SmallOrder.represent ct size
  exact ⟨OrderEmbedding.ofMapLEIff (fun x => deg (a x)) fun x y =>
    (deg_le _ _).trans (h x y).symm⟩

/-- The continuum hypothesis suffices for the ordinary conjecture.
Neither of the two independence proofs assumes it. -/
theorem of_CH (ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1) : question :=
  fun _ _ b => aleph_one (b.trans ch.le)

end Sacks
