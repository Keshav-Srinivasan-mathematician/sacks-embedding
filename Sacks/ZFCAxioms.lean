import Sacks.BasicAxioms
import Sacks.Schemas
import Sacks.Selectors

/-!
# First-order ZFC with equality and membership

The two schemes range over all formulas with any finite number of parameters.
Choice is the existence of a choice function for each family of nonempty sets.
This theory has no additional symbols, axioms, or coding principles.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol
open scoped Flypitch

def ZFC : SentTheory L :=
  {extensionality, emptySet, pairing, unionSet, powerSet, infinity, foundation, choice} ∪
  (⋃ n : Nat, Set.range (@separation n)) ∪
  (⋃ n : Nat, Set.range (@replacement n))

theorem models (B : Type) [NontrivialCompleteBooleanAlgebra B] : ⊤ ⊩ₜ[U B] ZFC := by
  refine le_iInf fun f => le_iInf fun h => ?_
  rcases h with (a|b)|c
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact model_extensionality B
    · exact model_empty B
    · exact model_pairing B
    · exact model_union B
    · exact model_power B
    · exact model_infinity B
    · exact model_foundation B
    · exact model_choice B
  · obtain ⟨n,f,rfl⟩ := Set.mem_iUnion.mp b
    exact model_separation B f
  · obtain ⟨n,f,rfl⟩ := Set.mem_iUnion.mp c
    exact model_replacement B f

theorem consistent_of_forced (B : Type) [NontrivialCompleteBooleanAlgebra B]
    (f : sentence L) (h : ⊤ ⊩[U B] f) :
    SentTheory.is_consistent (insert f ZFC) := by
  apply consis_of_exists_bmodel (β:=B) (S:=U B)
  refine le_iInf fun g => le_iInf fun w => ?_
  rcases Set.mem_insert_iff.mp w with rfl|u
  · exact h
  exact (models B).trans (iInf_le_of_le g (iInf_le _ u))

end Sacks.Pure
