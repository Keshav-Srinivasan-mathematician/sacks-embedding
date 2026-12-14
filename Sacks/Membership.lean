import Sacks.Syntax

/-!
# Pure membership language

The sole nonlogical symbol is a binary relation. The underlying proof
calculus and de Bruijn syntax are Flypitch's. This reduct has neither
constant symbols nor function symbols.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch

def L : Language.{1} where
  functions _ := PEmpty
  relations := ZFC_rel

/-- The membership reduct of the full Boolean-valued universe. -/
def U (B : Type) [NontrivialCompleteBooleanAlgebra B] : bStructure L B where
  carrier := bSet B
  fun_map f := nomatch f
  rel_map := bSet_model_rel_map
  eq := (· =ᴮ ·)
  eq_refl := bv_eq_refl
  eq_symm _ _ := bv_eq_symm
  eq_trans _ := bv_eq_trans
  fun_congr := by intro n f; cases f
  rel_congr := (V B).rel_congr

instance (B : Type) [NontrivialCompleteBooleanAlgebra B] : Nonempty (U B) := ⟨bSet.empty⟩

abbrev T := bounded_term L
abbrev F := bounded_formula L
abbrev Env (B : Type) [NontrivialCompleteBooleanAlgebra B] := DVec (bSet B)

variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def push (v : Env B n) (x : bSet B) : Env B (n+1) := DVec.cons x v
def val (v : Env B n) (f : F n) : B :=
  boolean_realize_bounded_formula (S:=U B) v f DVec.nil
def tm (v : Env B n) (t : T n) : bSet B :=
  boolean_realize_bounded_term (S:=U B) v t DVec.nil

def z : T (n+1) := bd_var ⟨0,Nat.zero_lt_succ n⟩
def up (t : T n) : T (n+1) := t ↑ᵇ 1
def s : T (n+2) := up z
def t₂ : T (n+3) := up s
def t₃ : T (n+4) := up t₂
def t₄ : T (n+5) := up t₃
def t₅ : T (n+6) := up t₄

def mem (x y : T n) : F n := @bounded_formula_of_relation L 2 n ZFC_rel.ε x y

@[simp] theorem tm_z (v : Env B n) (x : bSet B) : tm (push v x) z = x := rfl
@[simp] theorem tm_up (v : Env B n) (x : bSet B) (a : T n) :
    tm (push v x) (up a) = tm v a :=
  boolean_realize_bounded_term_subst_lift (S:=U B) v x a DVec.nil
@[simp] theorem val_mem (v : Env B n) (x y : T n) :
    val v (mem x y) = (tm v x ∈ᴮ tm v y) := rfl
@[simp] theorem val_eq (v : Env B n) (x y : T n) :
    val v (bd_equal x y) = (tm v x =ᴮ tm v y) := rfl
@[simp] theorem val_imp (v : Env B n) (f g : F n) :
    val v (bd_imp f g) = (val v f ⇒ᵇ val v g) := rfl
@[simp] theorem val_and (v : Env B n) (f g : F n) :
    val v (bd_and f g) = val v f ⊓ val v g :=
  boolean_realize_bounded_formula_and (S:=U B)
@[simp] theorem val_or (v : Env B n) (f g : F n) :
    val v (bd_or f g) = val v f ⊔ val v g :=
  boolean_realize_bounded_formula_or (S:=U B)
@[simp] theorem val_not (v : Env B n) (f : F n) :
    val v (bd_not f) = (val v f)ᶜ :=
  boolean_realize_bounded_formula_not (S:=U B)
@[simp] theorem val_bi (v : Env B n) (f g : F n) :
    val v (bd_biimp f g) = (val v f ↔ᵇ val v g) := val_and _ _ _
@[simp] theorem val_all (v : Env B n) (f : F (n+1)) :
    val v (bd_all f) = ⨅ x : bSet B, val (push v x) f := rfl
@[simp] theorem val_ex (v : Env B n) (f : F (n+1)) :
    val v (bd_ex f) = ⨆ x : bSet B, val (push v x) f :=
  boolean_realize_bounded_formula_ex (S:=U B)

theorem push_ext (v : Env B n) (f : F (n+1)) : B_ext fun x => val (push v x) f := by
  intro x y
  refine le_trans (inf_le_inf ?_ le_rfl)
    (boolean_realize_bounded_formula_congr (S:=U B) inferInstance (push v x) (push v y) f DVec.nil)
  apply le_iInf
  intro i
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    change _ ≤ ((v.nth _ _) =ᴮ (v.nth _ _))
    exact bv_refl

theorem subst_ex (x : bSet B) (f : bSet B → B) (h : B_ext f) :
    (⨆ y, (y =ᴮ x) ⊓ f y) = f x := by
  apply le_antisymm
  · exact iSup_le fun y => h y x
  · exact le_iSup_of_le x (le_inf bv_refl le_rfl)

theorem coext (x y : bSet B) : (⨅ a, ((a ∈ᴮ x) ↔ᵇ (a ∈ᴮ y))) = (x =ᴮ y) := by
  apply le_antisymm (bSet_axiom_of_extensionality _ _)
  exact le_iInf fun _ => iff_iff.mpr fun _ l =>
    ⟨mem_congr bv_refl l,mem_congr bv_refl (bv_symm l)⟩

theorem none_in (x : bSet B) : (x ∈ᴮ (∅ : bSet B)) = ⊥ :=
  bot_unique (bot_of_mem_empty le_rfl)

theorem in_two (a x y : bSet B) :
    (a ∈ᴮ ({x,y} : bSet B)) = ((a =ᴮ x) ⊔ (a =ᴮ y)) := by
  rw [mem_insert1,mem_singleton_bSet,none_in,sup_bot_eq]

theorem sub_all (x y : bSet B) : (⨅ a, ((a ∈ᴮ x) ⇒ᵇ (a ∈ᴮ y))) = (x ⊆ᴮ y) := by
  rw [subset_unfold]
  exact (bounded_forall (v:=x) (ϕ:=fun a => a ∈ᴮ y)
    (h_congr:=fun _ _ => mem_congr inf_le_left bv_refl inf_le_right)).symm

end Sacks.Pure
