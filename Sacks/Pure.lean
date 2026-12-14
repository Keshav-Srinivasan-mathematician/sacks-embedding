import Sacks.ZFCAxioms
import Sacks.Eliminate
import Sacks.Equivalent

/-!
# Independence in the pure membership language

The sentence is obtained by syntactically eliminating all function symbols.
Use the two Boolean models, now with the pure ZFC axioms verified directly.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch

/-- A single first-order sentence in the language with just ∈ and equality. -/
def conjecture : sentence L := translate Domain.sentence

theorem value (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    ⟦conjecture⟧[U B] = statement B := by
  rw [conjecture,translate_value,Domain.equivalent,conjecture_value]

theorem positive : ⊤ ⊩[U Collapse.B] conjecture := by
  rw [forced_in,value]
  exact Collapse.yes

theorem negative : ⊤ ⊩[U Matching.B] (bd_not conjecture : sentence L) := by
  rw [forced_in,boolean_realize_sentence_not,value]
  exact Matching.no

theorem independence :
    (¬ (ZFC ⊢ₛ' conjecture)) ∧
    (¬ (ZFC ⊢ₛ' (bd_not conjecture : sentence L))) :=
  ⟨unprovable_of_model_neg _ (models _) nontrivial_bot_lt_top negative,
    unprovable_of_model_neg (U Collapse.B) (models _) nontrivial_bot_lt_top
      (forced_in_not.mpr positive)⟩

theorem consistency :
    SentTheory.is_consistent (insert conjecture ZFC) ∧
    SentTheory.is_consistent (insert (bd_not conjecture : sentence L) ZFC) :=
  ⟨consistent_of_forced _ _ positive,consistent_of_forced _ _ negative⟩

end Sacks.Pure
