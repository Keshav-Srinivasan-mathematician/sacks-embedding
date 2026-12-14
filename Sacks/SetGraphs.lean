import Sacks.Membership

/-!
# Definitions by membership

The formulas below specify the empty set, unordered and ordered pairs,
union, power set, successor and the least inductive set. Each correctness
lemma identifies the full Boolean value, including on overlapping names.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def isEmpty (a : T n) : F n := bd_all (bd_not (mem z (up a)))

def sub (a b : T n) : F n := bd_all (bd_imp (mem z (up a)) (mem z (up b)))

def two (a x y : T n) : F n := bd_all (bd_biimp (mem z (up a))
  (bd_or (bd_equal z (up x)) (bd_equal z (up y))))

def one (a x : T n) : F n := bd_all (bd_biimp (mem z (up a)) (bd_equal z (up x)))

def isPair (a x y : T n) : F n :=
  bd_ex (bd_and (one z (up x)) (bd_ex (bd_and
    (two z (up (up x)) (up (up y))) (two (up (up a)) s z))))

def isUnion (a x : T n) : F n := bd_all (bd_biimp (mem z (up a))
  (bd_ex (bd_and (mem z (up (up x))) (mem s z))))

def isPower (a x : T n) : F n :=
  bd_all (bd_biimp (mem z (up a)) (sub z (up x)))

def isSucc (a x : T n) : F n := bd_all (bd_biimp (mem z (up a))
  (bd_or (bd_equal z (up x)) (mem z (up x))))

def inductiveSet (a : T n) : F n :=
  bd_and (bd_ex (bd_and (isEmpty z) (mem z (up a))))
    (bd_all (bd_imp (mem z (up a)) (bd_ex (bd_and (isSucc z s) (mem z (up (up a)))))))

def isOmega (a : T n) : F n :=
  bd_and (inductiveSet a) (bd_all (bd_imp (inductiveSet z) (sub (up a) z)))

@[simp] theorem val_empty (v : Env B n) (a : T n) :
    val v (isEmpty a) = (tm v a =ᴮ (∅ : bSet B)) := by
  rw [← coext]
  simp only [isEmpty,val_all,val_not,val_mem,tm_z,tm_up,none_in]
  apply iInf_congr
  intro x
  simp [equivB,implies,imp]

@[simp] theorem val_sub (v : Env B n) (a b : T n) :
    val v (sub a b) = (tm v a ⊆ᴮ tm v b) := by
  simp only [sub,val_all,val_imp,val_mem,tm_z,tm_up,sub_all]

@[simp] theorem val_two (v : Env B n) (a x y : T n) :
    val v (two a x y) = (tm v a =ᴮ ({tm v x,tm v y} : bSet B)) := by
  rw [← coext]
  simp only [two,val_all,val_bi,val_mem,val_or,val_eq,tm_z,tm_up,in_two]

@[simp] theorem val_one (v : Env B n) (a x : T n) :
    val v (one a x) = (tm v a =ᴮ ({tm v x} : bSet B)) := by
  rw [← coext]
  simp only [one,val_all,val_bi,val_mem,val_eq,tm_z,tm_up,mem_singleton_bSet,none_in,sup_bot_eq]

theorem ext_two (a x : bSet B) :
    B_ext (fun t => (a =ᴮ ({x,t} : bSet B))) ∧ B_ext (fun t => (a =ᴮ ({t,x} : bSet B))) :=
  ⟨fun _ _ => bv_trans inf_le_right (subst_congr_insert1_left'' inf_le_left),
   fun _ _ => bv_trans inf_le_right (subst_congr_insert1_right'' inf_le_left)⟩

@[simp] theorem val_pair (v : Env B n) (a x y : T n) :
    val v (isPair a x y) = (tm v a =ᴮ pair (tm v x) (tm v y)) := by
  simp only [isPair,val_ex,val_and,val_two,val_one,s,tm_z,tm_up]
  have h (u : bSet B) := subst_ex ({tm v x,tm v y} : bSet B) _ (ext_two (tm v a) u).1
  simp only [h]
  exact subst_ex _ _ (ext_two _ _).2

@[simp] theorem val_union (v : Env B n) (a x : T n) :
    val v (isUnion a x) = (tm v a =ᴮ bv_union (tm v x)) := by
  rw [← coext]
  simp only [isUnion,val_all,val_bi,val_mem,val_ex,val_and,s,tm_z,tm_up]
  exact iInf_congr fun _ => congrArg _ (ba_ext fun _ => mem_bv_union_iff.symm)

@[simp] theorem val_power (v : Env B n) (a x : T n) :
    val v (isPower a x) = (tm v a =ᴮ bv_powerset (tm v x)) := by
  rw [← coext]
  simp only [isPower,val_all,val_bi,val_mem,val_sub,tm_z,tm_up]
  exact iInf_congr fun _ => congrArg _ (ba_ext fun _ => bv_powerset_spec)

@[simp] theorem val_succ (v : Env B n) (a x : T n) :
    val v (isSucc a x) = (tm v a =ᴮ bSet.succ (tm v x)) := by
  rw [← coext]
  simp only [isSucc,val_all,val_bi,val_mem,val_or,val_eq,tm_z,tm_up,bSet.succ]
  exact iInf_congr fun _ => congrArg _ mem_insert1.symm

def indVal (a : bSet B) : B :=
  ((∅ : bSet B) ∈ᴮ a) ⊓ ⨅ x, ((x ∈ᴮ a) ⇒ᵇ (bSet.succ x ∈ᴮ a))

@[simp] theorem val_inductive (v : Env B n) (a : T n) :
    val v (inductiveSet a) = indVal (tm v a) := by
  simp only [inductiveSet,val_and,val_ex,val_empty,val_all,val_imp,val_mem,val_succ,s,tm_z,tm_up]
  exact congrArg₂ (· ⊓ ·) (subst_ex _ _ B_ext_mem_left)
    (iInf_congr fun _ => congrArg _ (subst_ex _ _ B_ext_mem_left))

theorem ind_omega {p : B} : p ≤ indVal bSet.omega := by
  refine le_inf ?_ omega_closed_under_succ
  have h := of_nat_mem_omega (𝔹:=B) (n:=0) (Γ:=p)
  exact mem_congr (bv_refl.trans (by rw [show (of_nat 0 : bSet B) = ∅ from check_empty_eq_empty])) bv_refl h

theorem least_ind {p : B} {a : bSet B} (h : p ≤ indVal a) : p ≤ (bSet.omega ⊆ᴮ a) := by
  have every (i : Nat) : p ≤ (of_nat i ∈ᴮ a) := by
    induction i with
    | zero =>
      rw [show (of_nat 0 : bSet B) = ∅ from check_empty_eq_empty]
      exact h.trans inf_le_left
    | succ i ih =>
      rw [check_succ_eq_succ_check]
      exact mpB (le_iInf_iff.mp (h.trans inf_le_right) _) ih
  rw [subset_unfold]
  exact le_iInf fun i => imp_intro fun q l _ _ => l.trans (every i.down)

@[simp] theorem val_omega (v : Env B n) (a : T n) :
    val v (isOmega a) = (tm v a =ᴮ bSet.omega) := by
  simp only [isOmega,val_and,val_inductive,val_all,val_imp,val_sub,tm_z,tm_up]
  apply ba_ext
  intro p
  constructor
  · intro h
    exact subset_ext (mpB (le_iInf_iff.mp (h.trans inf_le_right) _) ind_omega)
      (least_ind (h.trans inf_le_left))
  intro h
  have move (x : bSet B) {q : B} (l : q ≤ p) : q ≤ (x ∈ᴮ tm v a) ↔ q ≤ (x ∈ᴮ bSet.omega) :=
    ⟨mem_congr bv_refl (l.trans h),mem_congr bv_refl (l.trans (bv_symm h))⟩
  refine le_inf (le_inf ((move _ le_rfl).mpr ((ind_omega (p:=p)).trans inf_le_left))
    (le_iInf fun x => imp_intro fun q l _ g => (move _ l).mpr
      (mpB (le_iInf_iff.mp ((ind_omega (p:=q)).trans inf_le_right) x) ((move _ l).mp g)))) ?_
  refine le_iInf fun x => imp_intro fun q l _ g => ?_
  rw [← sub_all]
  have b := least_ind g
  rw [← sub_all] at b
  exact le_iInf fun y => imp_intro fun r k _ u =>
    mpB (k.trans (le_iInf_iff.mp b y)) ((move _ (k.trans l)).mp u)

end Sacks.Pure
