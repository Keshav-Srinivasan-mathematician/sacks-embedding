import Sacks.MachineFormula

/-!
The first-order set-theoretic sentence for Sacks's question, in the
language of Flypitch's ZFC. The syntax has no new constants. The tags
v0, v1, ... are de Bruijn variables, starting at the innermost binder.
The ordinary graph convention for a map to a quotient is used:
real representatives can vary within one degree.
-/

set_option autoImplicit false
noncomputable section
namespace Sacks
namespace Syntax
open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

/-- y is the i-th column of s. -/
def columnF (y s i : T n) : F n :=
  forN (bi (mem' v0 (up y))
    (exN (bd_and (pairN (up i) v0) (mem' v0 (up (up s))))))

theorem column_val {v : Env B n} {y s i : T n} {a z : RealB B} {j : Nat}
    (hy : tm v y = nomega a) (hs : tm v s = nomega z) (hi : tm v i = of_nat j) :
    val v (columnF y s i) = (a ≈ᵣ row z j) := by
  rw [columnF,val_forN,same]
  apply iInf_congr
  intro k
  have g := pairN_has (v:=num v k) (t:=up i) (u:=v0) (a:=j) (b:=k)
    (by simp only [num,tm_up,hi]) rfl
  unfold Has at g
  rw [val_bi,val_exN]
  simp only [val_and,g]
  rw [sup_pick]
  simp only [val_mem,num,tm_v0,tm_up,hy,hs,nat_bit,row]

def orderF (R : T n) : F n :=
  bd_and
    (bd_and (forR (factPair v0 v0 (up R)))
      (forR (forR (bd_imp (bd_and (factPair v1 v0 (up (up R)))
        (factPair v0 v1 (up (up R)))) (bd_equal v1 v0)))))
    (forR (forR (forR (bd_imp (bd_and (factPair v2 v1 (up (up (up R))))
      (factPair v1 v0 (up (up (up R))))) (factPair v2 v0 (up (up (up R))))))))

/-- For every x there is a sequence s containing all predecessors of x. -/
def locallyF (R : T n) : F n :=
  forR (exR (forR (bd_imp (factPair v0 v2 (up (up (up R))))
    (exN (columnF v1 v2 v0)))))

/-- Total graph on representatives preserving and reflecting comparison. -/
def graphF (R G : T n) : F n :=
  bd_and (forR (exR (factPair v1 v0 (up (up G)))))
    (forR (forR (forR (forR
      (bd_imp (bd_and (factPair v3 v1 (up (up (up (up G)))))
                       (factPair v2 v0 (up (up (up (up G))))))
        (bi (factPair v3 v2 (up (up (up (up R))))) (redF v1 v0)))))))

theorem order_val (v : Env B n) (R : T n) :
    val v (orderF R) = isOrder (fromSet (tm v R)) := by
  simp only [orderF, isOrder, val_and, val_forR, val_imp, factPair, val_eq, val_mem,
    tm_pair, v2, v1, real, tm_up, tm_v0, real_eq]
  rfl

theorem locally_val (v : Env B n) (R : T n) :
    val v (locallyF R) = locallyCountable (fromSet (tm v R)) := by
  simp only [locallyF,locallyCountable,covers,val_forR,val_exR,val_imp,val_exN]
  apply iInf_congr; intro x
  apply iSup_congr; intro s
  apply iInf_congr; intro y
  congr 1
  · simp only [factPair,val_mem,tm_pair,v2,v1,real,tm_up,tm_v0]; rfl
  · apply iSup_congr; intro i
    apply column_val <;> simp only [v1,v2,real,num,tm_up,tm_v0]

theorem graph_val (v : Env B n) (R G : T n) :
    val v (graphF R G) = realizes (fromSet (tm v R)) (fromSet (tm v G)) := by
  simp only [graphF,realizes,val_forR,val_exR,val_and,val_imp,val_bi]
  apply congrArg₂ (· ⊓ ·)
  · simp only [factPair,val_mem,tm_pair,v1,real,tm_up,tm_v0]; rfl
  apply iInf_congr; intro x
  apply iInf_congr; intro y
  apply iInf_congr; intro u
  apply iInf_congr; intro w
  rw [redF_val (a:=u) (b:=w) (by simp only [v1,real,tm_up,tm_v0]) (by rfl)]
  simp only [factPair,val_mem,tm_pair,v3,v2,v1,real,tm_up,tm_v0]
  rfl

end Syntax

open Fol bSet Syntax
open scoped Flypitch

/-- A single sentence of first-order set theory. It contains no
parameter for a forcing, an oracle enumeration, CH, or a model. -/
def conjecture : sentence L_ZFC :=
  bd_all (bd_imp (bd_and (orderF v0) (locallyF v0)) (bd_ex (graphF v1 v0)))

theorem conjecture_value (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    ⟦conjecture⟧[V B] = statement B := by
  change val (B:=B) DVec.nil conjecture = _
  simp only [conjecture,val_all,val_imp,val_and,order_val,locally_val,val_ex,
    graph_val,v1,tm_v0,tm_up]
  refine Eq.trans ?_ (rel_all (fun R : RelB B => hypothesis R ⇒ᵇ ⨆ G, realizes R G))
  apply iInf_congr; intro R
  unfold hypothesis
  exact congrArg (implies _) (rel_ex (realizes (fromSet R)))

theorem positive_bridge (B : Type) [NontrivialCompleteBooleanAlgebra B]
    (h : ⊤ ≤ statement B) : ¬ (ZFC ⊢ₛ' (bd_not conjecture : sentence L_ZFC)) := by
  apply unprovable_of_model_neg (V B) bSet_models_ZFC nontrivial_bot_lt_top
  rw [forced_in_not,forced_in,conjecture_value]
  exact h

theorem negative_bridge (B : Type) [NontrivialCompleteBooleanAlgebra B]
    (h : ⊤ ≤ (statement B)ᶜ) : ¬ (ZFC ⊢ₛ' conjecture) := by
  apply unprovable_of_model_neg (V B) bSet_models_ZFC nontrivial_bot_lt_top
  rw [forced_in,boolean_realize_sentence_not,conjecture_value]
  exact h

end Sacks
