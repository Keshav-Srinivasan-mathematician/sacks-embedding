import Sacks.Pure
import Sacks.Height

/-!
# A height-three counterexample on the reals

The extra sentence says that a locally countable order on the whole power
set of ω has height exactly three and admits no embedding. The size is
therefore exactly the continuum. We prove both directions of independence
of this more specific counterexample sentence as well.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Fol bSet
open scoped Flypitch

namespace Syntax

variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def strictF (R x y : T n) : F n := bd_and (factPair x y R) (bd_not (bd_equal x y))

def threeF (R : T n) : F n :=
  let S := up (up (up R))
  exR (exR (exR (bd_and (strictF S v2 v1) (strictF S v1 v0))))

def fourF (R : T n) : F n :=
  let S := up (up (up (up R)))
  exR (exR (exR (exR (bd_and (strictF S v3 v2)
    (bd_and (strictF S v2 v1) (strictF S v1 v0))))))

def heightF (R : T n) := bd_and (threeF R) (bd_not (fourF R))

theorem height_val (v : Env B n) (R : T n) :
    val v (heightF R) = heightThree (fromSet (tm v R)) := by
  simp only [heightF,threeF,fourF,strictF,heightThree,three,four,strict,val_exR,
    val_and,val_not,factPair,val_mem,val_eq,tm_pair,v1,v2,v3,real,tm_v0,tm_up,real_eq]
  rfl

def badOrder : sentence L_ZFC :=
  bd_ex (bd_and (bd_and (orderF v0) (locallyF v0))
    (bd_and (heightF v0) (bd_not (bd_ex (graphF v1 v0)))))

def bad (B : Type) [NontrivialCompleteBooleanAlgebra B] : B :=
  ⨆ R : RelB B, hypothesis R ⊓ (heightThree R ⊓ (⨆ G, realizes R G)ᶜ)

theorem badOrder_val (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    ⟦badOrder⟧[V B] = bad B := by
  change val (B:=B) .nil badOrder = _
  simp only [badOrder,val_ex,val_and,order_val,locally_val,height_val,val_not,graph_val,
    v1,tm_v0,tm_up]
  refine Eq.trans ?_ (rel_ex (fun R : RelB B =>
    hypothesis R ⊓ (heightThree R ⊓ (⨆ G, realizes R G)ᶜ)))
  apply iSup_congr
  intro R
  rw [rel_ex (realizes (fromSet R))]
  rfl

end Syntax

namespace Pure

def counterexample : sentence L := translate Syntax.badOrder

theorem counterexample_true : ⊤ ⊩[U Matching.B] counterexample := by
  rw [forced_in,counterexample,translate_value,Syntax.badOrder_val]
  refine le_iSup_of_le (Obstruction.order Matching.B) (le_inf
    (le_inf Obstruction.order_ok Obstruction.local_ok) (le_inf Obstruction.height ?_))
  apply notB_intro
  intro p _ pn e
  obtain ⟨g,q,_,qn,h⟩ := pickB pn e
  exact Matching.no_embedding q qn (Classical.choice (select_embedding h))

theorem counterexample_false : ⊤ ⊩[U Collapse.B] (bd_not counterexample : sentence L) := by
  rw [forced_in,boolean_realize_sentence_not,counterexample,translate_value,Syntax.badOrder_val]
  apply notB_intro
  intro p _ pn e
  obtain ⟨R,q,_,qn,h⟩ := pickB pn e
  exact impossible qn (mpB (le_top.trans (le_iInf_iff.mp Collapse.yes R)) (h.trans inf_le_left))
    (h.trans (inf_le_right.trans inf_le_right))

theorem counterexample_independence :
    (¬ (ZFC ⊢ₛ' counterexample)) ∧
    (¬ (ZFC ⊢ₛ' (bd_not counterexample : sentence L))) :=
  ⟨unprovable_of_model_neg _ (models _) nontrivial_bot_lt_top counterexample_false,
    unprovable_of_model_neg (U Matching.B) (models _) nontrivial_bot_lt_top
      (forced_in_not.mpr counterexample_true)⟩

theorem counterexample_consistency :
    SentTheory.is_consistent (insert counterexample ZFC) ∧
    SentTheory.is_consistent (insert (bd_not counterexample : sentence L) ZFC) :=
  ⟨consistent_of_forced _ _ counterexample_true,consistent_of_forced _ _ counterexample_false⟩

end Pure
end Sacks
