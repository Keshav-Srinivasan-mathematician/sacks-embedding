import Sacks.SetGraphs

/-!
# Elimination of the five function symbols

This is a syntax transformation, uniform in the input formula. A fresh
variable is bound at each term application. The transformation works with
open formulas as well, so shifting under binders is explicit. Correctness
is proved for every nontrivial complete Boolean algebra.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

variable {m l : Nat}

abbrev Args (m l : Nat) := DVec (T m) l
abbrev Subst (n m : Nat) := Fin n → T m
def weaken (σ : Subst n m) : Subst n (m+1) := fun i => up (σ i)
def extend (σ : Subst n m) : Subst (n+1) (m+1) := Fin.cases z (weaken σ)
def raiseArgs (xs : Args m l) : Args (m+1) l := xs.map up

def symbol : ∀ {l}, ZFC_func l → Args m l → T m → F m
  | _, .emptyset, _, a => isEmpty a
  | _, .ω, _, a => isOmega a
  | _, .P, .cons x .nil, a => isPower a x
  | _, .Union, .cons x .nil, a => isUnion a x
  | _, .pr, .cons x (.cons y .nil), a => isPair a x y

def graph : ∀ {l m}, bounded_preterm L_ZFC n l → Subst n m → Args m l → T m → F m
  | _, _, .bd_var i, σ, _, a => bd_equal a (σ i)
  | _, _, .bd_func f, _, xs, a => symbol f xs a
  | _, _, .bd_app f t, σ, xs, a =>
      bd_ex (bd_and (graph t (weaken σ) .nil z)
        (graph f (weaken σ) (.cons z (raiseArgs xs)) (up a)))

def relation : ∀ {l}, ZFC_rel l → Args m l → F m
  | _, .ε, .cons x (.cons y .nil) => mem x y

def erase : ∀ {n l m}, bounded_preformula L_ZFC n l → Subst n m → Args m l → F m
  | _, _, _, .bd_falsum, _, _ => bd_falsum
  | _, _, _, .bd_equal a b, σ, _ =>
      bd_ex (bd_and (graph a (weaken σ) .nil z) (graph b (weaken σ) .nil z))
  | _, _, _, .bd_rel r, _, xs => relation r xs
  | _, _, _, .bd_apprel f t, σ, xs =>
      bd_ex (bd_and (graph t (weaken σ) .nil z)
        (erase f (weaken σ) (.cons z (raiseArgs xs))))
  | _, _, _, .bd_imp a b, σ, _ => bd_imp (erase a σ .nil) (erase b σ .nil)
  | _, _, _, .bd_all f, σ, _ => bd_all (erase f (extend σ) .nil)

def translate (f : Syntax.F n) : F n := erase f bd_var .nil

def Matches (v : Env B m) (σ : Subst n m) (w : Env B n) : Prop :=
  ∀ i, tm v (σ i) = w.nth i.val i.isLt

variable {v : Env B m} {σ : Subst n m} {w : Env B n}

theorem Matches.weakened (h : Matches v σ w) (x : bSet B) :
    Matches (push v x) (weaken σ) w := by
  intro i
  exact (tm_up v x (σ i)).trans (h i)

theorem Matches.extended (h : Matches v σ w) (x : bSet B) :
    Matches (push v x) (extend σ) (push w x) := by
  intro i
  cases i using Fin.cases with
  | zero => simp only [extend,Fin.cases_zero,tm_z]; rfl
  | succ j =>
    simp only [extend,Fin.cases_succ]
    exact h.weakened x j

theorem args_val (v : Env B m) (x : bSet B) (xs : Args m l) :
    (raiseArgs xs).map (tm (push v x)) = xs.map (tm v) := by
  unfold raiseArgs
  induction xs with
  | nil => rfl
  | cons t ts ih => simp only [DVec.map,tm_up,ih]

theorem symbol_val (v : Env B m) (f : ZFC_func l) (xs : Args m l) (a : T m) :
    val v (symbol f xs a) = (tm v a =ᴮ bSet_model_fun_map f (xs.map (tm v))) := by
  cases f with
  | emptyset => cases xs; exact val_empty _ _
  | ω => cases xs; exact val_omega _ _
  | P => match xs with | .cons _ .nil => exact val_power _ _ _
  | Union => match xs with | .cons _ .nil => exact val_union _ _ _
  | pr => match xs with | .cons _ (.cons _ .nil) => exact val_pair _ _ _ _

theorem graph_val (u : bounded_preterm L_ZFC n l) (h : Matches v σ w)
    (xs : Args m l) (a : T m) :
    val v (graph u σ xs a) =
      (tm v a =ᴮ boolean_realize_bounded_term (S:=V B) w u (xs.map (tm v))) := by
  induction u generalizing m with
  | bd_var i => rw [graph,val_eq,h i]; rfl
  | bd_func f => exact symbol_val v f xs a
  | bd_app f t ih it =>
    rw [graph,val_ex]
    simp only [val_and,it (h.weakened _),tm_z,DVec.map]
    rw [subst_ex _ _ (push_ext v _),ih (h.weakened _),tm_up]
    simp only [DVec.map,tm_z,args_val]
    rfl

theorem erase_val (u : bounded_preformula L_ZFC n l) (h : Matches v σ w) (xs : Args m l) :
    val v (erase u σ xs) =
      boolean_realize_bounded_formula (S:=V B) w u (xs.map (tm v)) := by
  induction u generalizing m with
  | bd_falsum => rfl
  | bd_equal a b =>
    rw [erase,val_ex]
    simp only [val_and,graph_val a (h.weakened _),tm_z,DVec.map]
    rw [subst_ex _ _ (push_ext v _),graph_val b (h.weakened _),tm_z]
    rfl
  | bd_rel r =>
    cases r
    match xs with | .cons _ (.cons _ .nil) => rfl
  | bd_apprel f t ih =>
    rw [erase,val_ex]
    simp only [val_and,graph_val t (h.weakened _),tm_z,DVec.map]
    rw [subst_ex _ _ (push_ext v _),ih (h.weakened _)]
    simp only [DVec.map,tm_z,args_val]
    rfl
  | bd_imp a b ia ib =>
    cases xs
    rw [erase,val_imp,ia h,ib h]
    rfl
  | bd_all f ih =>
    cases xs
    rw [erase,val_all]
    exact iInf_congr fun x => ih (h.extended x) .nil

theorem translate_val (v : Env B n) (f : Syntax.F n) : val v (translate f) = Syntax.val v f :=
  erase_val f (w:=v) (σ:=bd_var) (fun _ => rfl) .nil

theorem translate_value (B : Type) [NontrivialCompleteBooleanAlgebra B] (f : sentence L_ZFC) :
    ⟦translate f⟧[U B] = ⟦f⟧[V B] :=
  translate_val (B:=B) .nil f

end Sacks.Pure
