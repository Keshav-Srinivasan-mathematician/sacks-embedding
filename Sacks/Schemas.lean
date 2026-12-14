import Sacks.Membership

/-!
# Separation and replacement with parameters

For separation, the distinguished variable has index 0. For replacement
the input has index 1 and the output index 0. The remaining n free variables
are parameters. The range in the conclusion is exact in both directions.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def skipOne (f : F (n+1)) : F (n+2) := f ↑ᶠᵇ' 1 # 1
def skipTwo (f : F (n+2)) : F (n+3) := f ↑ᶠᵇ' 1 # 2

/-- For each set X, collect precisely its elements satisfying f. -/
def separation (f : F (n+1)) : sentence L :=
  bd_alls n (bd_all (bd_ex (bd_all (bd_biimp (mem z s)
    (bd_and (mem z t₂) (skipOne (skipOne f)))))))

/-- At x, a unique y satisfies f. -/
def uniqueValue (f : F (n+2)) : F (n+2) :=
  bd_ex (bd_and (skipTwo f) (bd_all (bd_imp (skipOne (skipTwo f)) (bd_equal z s))))

/-- In the context x, y, Y, X, parameters, apply f to x, y. -/
def rangeTest (f : F (n+2)) : F (n+4) :=
  subst0_bounded_formula (skipTwo (skipTwo (skipTwo f))) s

def replacement (f : F (n+2)) : sentence L :=
  bd_alls n (bd_all (bd_imp
    (bd_all (bd_imp (mem z s) (uniqueValue f)))
    (bd_ex (bd_all (bd_biimp (mem z s)
      (bd_ex (bd_and (mem z t₃) (rangeTest f))))))))

variable (v : Env B n)

theorem skip1_val (f : F (n+1)) (x a : bSet B) :
    val (push (push v a) x) (skipOne f) = val (push v x) f :=
  boolean_realize_bounded_formula_insert_lift (S:=U B) (push v x) a 1 (by omega) f .nil

theorem skip2_val (f : F (n+2)) (x y a : bSet B) :
    val (push (push (push v a) x) y) (skipTwo f) = val (push (push v x) y) f :=
  boolean_realize_formula_insert_lift2 (S:=U B) v y x a f

theorem range_val (f : F (n+2)) (x y X Y : bSet B) :
    val (push (push (push (push v X) Y) y) x) (rangeTest f) = val (push (push v x) y) f := by
  unfold rangeTest
  change boolean_realize_bounded_formula (S:=U B) _ _ .nil = _
  rw [boolean_realize_subst_formula0]
  change val (push (push (push (push (push v X) Y) y) x) y)
    (skipTwo (skipTwo (skipTwo f))) = _
  rw [skip2_val,skip2_val,skip2_val]

/-- Restrict the weights on the indices of X. -/
theorem separate (X : bSet B) (P : bSet B → B) (h : B_ext P) :
    ⊤ ≤ ⨆ Y : bSet B, ⨅ x, ((x ∈ᴮ Y) ↔ᵇ ((x ∈ᴮ X) ⊓ P x)) := by
  let Y := bSet.mk X.type X.func (fun i => X.bval i ⊓ P (X.func i))
  refine le_iSup_of_le Y (le_iInf fun x => iff_iff.mpr fun p _ => ?_)
  rw [mem_unfold,mem_unfold]
  constructor
  · intro g
    apply force_dense
    intro q l n
    obtain ⟨i,r,k,rn,w⟩ := pickB n (l.trans g)
    have a : r ≤ X.bval i ⊓ P (X.func i) := w.trans inf_le_left
    have b : r ≤ (x =ᴮ X.func i) := w.trans inf_le_right
    exact ⟨r,k,rn,le_inf (le_iSup_of_le i (le_inf (a.trans inf_le_left) b))
      ((le_inf (bv_symm b) (a.trans inf_le_right)).trans (h _ _))⟩
  intro g
  apply force_iSup
  intro q l n
  obtain ⟨i,r,k,rn,w⟩ := pickB n (l.trans (g.trans inf_le_left))
  have u := (k.trans l).trans (g.trans inf_le_right)
  exact ⟨i,r,k,rn,le_inf (le_inf (w.trans inf_le_left)
    ((le_inf (w.trans inf_le_right) u).trans (h _ _))) (w.trans inf_le_right)⟩

theorem model_separation (B : Type) [NontrivialCompleteBooleanAlgebra B] (f : F (n+1)) :
    ⊤ ⊩[U B] separation f := by
  rw [forced_in,separation,boolean_realize_sentence_bd_alls]
  apply le_iInf
  intro w
  change ⊤ ≤ val (B:=B) w _
  simp only [val_all,val_ex,val_bi,val_mem,val_and,t₂,s,tm_z,tm_up,skip1_val]
  exact le_iInf fun X => separate X _ (push_ext w f)

def uniqueB (P : bSet B → bSet B → B) (x : bSet B) : B :=
  ⨆ y, P x y ⊓ ⨅ u, (P x u ⇒ᵇ (u =ᴮ y))

theorem unique_val (f : F (n+2)) (x X : bSet B) :
    val (push (push v X) x) (uniqueValue f) =
      uniqueB (fun a b => val (push (push v a) b) f) x := by
  simp only [uniqueValue,uniqueB,val_ex,val_and,val_all,val_imp,val_eq,s,tm_z,tm_up,
    skip1_val,skip2_val]

theorem relational_ext (f : F (n+2)) (y : bSet B) :
    B_ext (fun x => val (push (push v x) y) f) := by
  intro x u
  refine le_trans (inf_le_inf ?_ le_rfl) (boolean_realize_bounded_formula_congr
    (S:=U B) inferInstance (push (push v x) y) (push (push v u) y) f .nil)
  apply le_iInf
  intro i
  cases i using Fin.cases with
  | zero => exact bv_refl
  | succ i =>
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ _ => exact bv_refl

theorem unique_eq {P : bSet B → bSet B → B} {p : B} {x a b : bSet B}
    (h : p ≤ uniqueB P x) (l : p ≤ P x a) (r : p ≤ P x b) : p ≤ (a =ᴮ b) := by
  apply force_dense
  intro q k n
  obtain ⟨y,t,m,tn,w⟩ := pickB n (k.trans h)
  have g := le_iInf_iff.mp (w.trans inf_le_right)
  exact ⟨t,m,tn,bv_trans (mpB (g a) ((m.trans k).trans l))
    (bv_symm (mpB (g b) ((m.trans k).trans r)))⟩

theorem replace (P : bSet B → bSet B → B) (h₁ : ∀ x, B_ext (P x))
    (h₂ : ∀ y, B_ext (fun x => P x y)) (X : bSet B) :
    ⊤ ≤ ((⨅ x, ((x ∈ᴮ X) ⇒ᵇ uniqueB P x)) ⇒ᵇ
      ⨆ Y : bSet B, ⨅ y, ((y ∈ᴮ Y) ↔ᵇ ⨆ x, (x ∈ᴮ X) ⊓ P x y)) := by
  refine imp_intro fun p l _ h => ?_
  have tot : p ≤ ⨅ x, ((x ∈ᴮ X) ⇒ᵇ ⨆ y, P x y) := by
    refine le_iInf fun x => imp_intro fun q k _ a => ?_
    exact (mpB (k.trans (le_iInf_iff.mp h x)) a).trans (iSup_mono fun _ => inf_le_left)
  have C := bSet_axiom_of_collection P (fun x y u => h₁ u x y) (fun x y u => h₂ u x y)
  have u := mpB ((l.trans C).trans (iInf_le _ X)) tot
  apply force_iSup
  intro q k n
  obtain ⟨Y,t,m,tn,g⟩ := pickB n (k.trans u)
  refine ⟨Y,t,m,tn,le_iInf fun y => iff_iff.mpr fun r d => ⟨mpB
    (d.trans (le_iInf_iff.mp (g.trans inf_le_right) y)),?_⟩⟩
  intro hy
  apply force_dense
  intro b w bn
  obtain ⟨x,c,e,cn,a⟩ := pickB bn (w.trans hy)
  have ct := (e.trans w).trans d
  have uv := mpB ((ct.trans (m.trans k)).trans (le_iInf_iff.mp h x)) (a.trans inf_le_left)
  have cover := mpB (ct.trans (le_iInf_iff.mp (g.trans inf_le_left) x)) (a.trans inf_le_left)
  obtain ⟨z,o,j,on,hz⟩ := pickB cn cover
  have eq := unique_eq (j.trans uv) (hz.trans inf_le_right) (j.trans (a.trans inf_le_right))
  exact ⟨o,j.trans e,on,mem_congr eq bv_refl (hz.trans inf_le_left)⟩

theorem model_replacement (B : Type) [NontrivialCompleteBooleanAlgebra B] (f : F (n+2)) :
    ⊤ ⊩[U B] replacement f := by
  rw [forced_in,replacement,boolean_realize_sentence_bd_alls]
  apply le_iInf
  intro w
  change ⊤ ≤ val (B:=B) w _
  simp only [val_all,val_imp,val_mem,val_ex,val_bi,val_and,t₃,t₂,s,tm_z,tm_up,unique_val,range_val]
  exact le_iInf fun X => replace _ (fun x => push_ext (push w x) f) (relational_ext w f) X

end Sacks.Pure
