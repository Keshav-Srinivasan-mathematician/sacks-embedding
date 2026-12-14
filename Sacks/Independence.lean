import Sacks.Positive
import Sacks.Negative

/-!
# Sacks's embedding conjecture

Both conclusions concern the same closed formula of Flypitch's language
of set theory. The proof is external, in Lean. Neither conclusion has
a set-theoretic hypothesis. In particular we do not add CH, a model
existence principle, or a forcing lemma as an axiom.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Fol bSet
open scoped Flypitch

/-- The order coded in the product model refutes the conjecture. -/
theorem unprovable : ¬ (ZFC ⊢ₛ' conjecture) :=
  negative_bridge Matching.B Matching.no

/-- The countably closed collapse gives the other direction. -/
theorem irrefutable : ¬ (ZFC ⊢ₛ' (bd_not conjecture : sentence L_ZFC)) :=
  Collapse.irrefutable

/-- Syntactic independence in the first-order proof system. -/
theorem independence :
    (¬ (ZFC ⊢ₛ' conjecture)) ∧
    (¬ (ZFC ⊢ₛ' (bd_not conjecture : sentence L_ZFC))) :=
  ⟨unprovable,irrefutable⟩

theorem consistent_insert (B : Type) [NontrivialCompleteBooleanAlgebra B]
    (φ : sentence L_ZFC) (h : ⊤ ⊩[V B] φ) :
    SentTheory.is_consistent (insert φ ZFC) := by
  apply consis_of_exists_bmodel (β:=B) (S:=V B)
  refine le_iInf fun ψ => le_iInf fun w => ?_
  rcases Set.mem_insert_iff.mp w with rfl|g
  · exact h
  · have m : ⊤ ⊩ₜ[V B] ZFC := bSet_models_ZFC
    exact m.trans (iInf_le_of_le ψ (iInf_le _ g))

/-- The corresponding two syntactic consistency statements. -/
theorem consistency :
    SentTheory.is_consistent (insert conjecture ZFC) ∧
    SentTheory.is_consistent (insert (bd_not conjecture : sentence L_ZFC) ZFC) := by
  constructor
  · apply consistent_insert Collapse.B
    rw [forced_in,conjecture_value]
    exact Collapse.yes
  · apply consistent_insert Matching.B
    rw [forced_in,boolean_realize_sentence_not,conjecture_value]
    exact Matching.no

end Sacks
