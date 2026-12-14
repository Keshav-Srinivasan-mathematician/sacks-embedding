import Flypitch4.Zfc
import Sacks.Statement

/-!
The bridge from Flypitch's first-order language to numbers, Cantor reals
and binary relations in the Boolean universe. A bounded formula here has a
fixed number of free variables. Its quantifiers can range over all sets.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Syntax
open Fol bSet
open scoped Flypitch

abbrev F := bounded_formula L_ZFC
abbrev T := bounded_term L_ZFC
abbrev Env (B : Type) [NontrivialCompleteBooleanAlgebra B] (n : Nat) := DVec (V B) n
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def val (v : Env B n) (f : F n) : B :=
  boolean_realize_bounded_formula (S:=V B) v f DVec.nil
def tm (v : Env B n) (t : T n) : bSet B :=
  boolean_realize_bounded_term (S:=V B) v t DVec.nil

def v0 : T (n+1) := bd_var ⟨0,Nat.zero_lt_succ n⟩
def up (t : T n) : T (n+1) := t ↑ᵇ 1
def push (v : Env B n) (x : bSet B) : Env B (n+1) := DVec.cons x v
def num (v : Env B n) (k : Nat) := push v (of_nat k)
def nomega (x : RealB B) : bSet B := bSet.mk (ULift Nat) (fun i => of_nat i.down) (fun i => x i.down)
def real (v : Env B n) (x : RealB B) := push v (nomega x)
def bind (v : Env B n) (x : bSet B) := push v x

@[simp] lemma tm_v0 (v : Env B n) (x : bSet B) : tm (push v x) v0 = x := rfl
@[simp] lemma tm_up (v : Env B n) (x : bSet B) (t : T n) :
    tm (push v x) (up t) = tm v t :=
  boolean_realize_bounded_term_subst_lift (S:=V B) v x t DVec.nil
@[simp] lemma tm_zero (v : Env B n) : tm v ∅' = bSet.empty := rfl
@[simp] lemma tm_pair (v : Env B n) (t u : T n) :
    tm v (pair' t u) = pair (tm v t) (tm v u) := rfl
@[simp] lemma val_mem (v : Env B n) (t u : T n) :
    val v (mem' t u) = (tm v t ∈ᴮ tm v u) := rfl
@[simp] lemma val_eq (v : Env B n) (t u : T n) :
    val v (bd_equal t u) = (tm v t =ᴮ tm v u) := rfl
@[simp] lemma val_imp (v : Env B n) (f g : F n) :
    val v (bd_imp f g) = (val v f ⇒ᵇ val v g) := rfl
@[simp] lemma val_and (v : Env B n) (f g : F n) :
    val v (bd_and f g) = val v f ⊓ val v g :=
  boolean_realize_bounded_formula_and (S:=V B)
@[simp] lemma val_or (v : Env B n) (f g : F n) :
    val v (bd_or f g) = val v f ⊔ val v g :=
  boolean_realize_bounded_formula_or (S:=V B)
@[simp] lemma val_not (v : Env B n) (f : F n) :
    val v (bd_not f) = (val v f)ᶜ :=
  boolean_realize_bounded_formula_not (S:=V B)
def bi (f g : F n) : F n := bd_and (bd_imp f g) (bd_imp g f)
@[simp] lemma val_bi (v : Env B n) (f g : F n) :
    val v (bi f g) = (val v f ↔ᵇ val v g) := val_and _ _ _
@[simp] lemma val_all (v : Env B n) (f : F (n+1)) :
    val v (bd_all f) = ⨅ x : bSet B, val (push v x) f := rfl
@[simp] lemma val_ex (v : Env B n) (f : F (n+1)) :
    val v (bd_ex f) = ⨆ x : bSet B, val (push v x) f :=
  boolean_realize_bounded_formula_ex (S:=V B)

lemma push_ext (v : Env B n) (f : F (n+1)) : B_ext (fun x => val (push v x) f) := by
  intro x y
  refine le_trans (inf_le_inf ?_ le_rfl)
    (boolean_realize_bounded_formula_congr (S:=V B) inferInstance
      (push v x) (push v y) f DVec.nil)
  apply le_iInf
  intro i
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i =>
    change _ ≤ ((v.nth _ _) =ᴮ (v.nth _ _))
    rw [bv_eq_refl]; exact le_top

def forN (f : F (n+1)) : F n := bd_all (bd_imp (mem' v0 ω') f)
def exN (f : F (n+1)) : F n := bd_ex (bd_and (mem' v0 ω') f)
def forR (f : F (n+1)) : F n := bd_all (bd_imp (mem' v0 (P' ω')) f)
def exR (f : F (n+1)) : F n := bd_ex (bd_and (mem' v0 (P' ω')) f)

@[simp] lemma val_forN (v : Env B n) (f : F (n+1)) :
    val v (forN f) = ⨅ k, val (num v k) f := by
  change (⨅ x : bSet B, (x ∈ᴮ bSet.omega ⟹ val (push v x) f)) = _
  rw [← bounded_forall (h_congr:=push_ext v f)]
  change (⨅ i : ULift Nat, (⊤ ⟹ val (num v i.down) f)) = _
  simp [imp,iInf_ulift]

@[simp] lemma val_exN (v : Env B n) (f : F (n+1)) :
    val v (exN f) = ⨆ k, val (num v k) f := by
  rw [exN,val_ex]
  simp only [val_and,val_mem,tm_v0]
  change (⨆ x : bSet B, (x ∈ᴮ bSet.omega) ⊓ val (push v x) f) = _
  rw [← bounded_exists (h_congr:=push_ext v f)]
  change (⨆ i : ULift Nat, ⊤ ⊓ val (num v i.down) f) = _
  simp [iSup_ulift]

lemma sub_nat (f : ULift Nat → B) :
    (bSet.mk _ (fun i => of_nat i.down) f ⊆ᴮ bSet.omega) = (⊤ : B) := by
  apply top_unique
  apply le_iInf
  intro i
  exact deduction.mp (of_nat_mem_omega (n:=i.down))

@[simp] lemma val_forR (v : Env B n) (f : F (n+1)) :
    val v (forR f) = ⨅ x, val (real v x) f := by
  change (⨅ x : bSet B, (x ∈ᴮ (𝒫 bSet.omega) ⟹ val (push v x) f)) = _
  rw [← bounded_forall (h_congr:=push_ext v f)]
  change (⨅ g : ULift Nat → B, ((bSet.mk _ (fun i => of_nat i.down) g ⊆ᴮ bSet.omega)
    ⟹ val (push v (bSet.mk _ (fun i => of_nat i.down) g)) f)) = _
  apply le_antisymm
  · refine le_iInf fun x => ?_
    refine iInf_le_of_le (fun i : ULift Nat => x i.down) ?_
    rw [sub_nat,imp,compl_top,bot_sup_eq]
    exact le_rfl
  · refine le_iInf fun g => ?_
    rw [sub_nat,imp,compl_top,bot_sup_eq]
    exact iInf_le (fun x => val (real v x) f) (fun i => g ⟨i⟩)

@[simp] lemma val_exR (v : Env B n) (f : F (n+1)) :
    val v (exR f) = ⨆ x, val (real v x) f := by
  rw [exR,val_ex]
  simp only [val_and,val_mem,tm_v0]
  change (⨆ x : bSet B, (x ∈ᴮ (𝒫 bSet.omega)) ⊓ val (push v x) f) = _
  rw [← bounded_exists (h_congr:=push_ext v f)]
  change (⨆ g : ULift Nat → B, (bSet.mk _ (fun i => of_nat i.down) g ⊆ᴮ bSet.omega)
    ⊓ val (push v (bSet.mk _ (fun i => of_nat i.down) g)) f) = _
  apply le_antisymm
  · refine iSup_le fun g => ?_
    rw [sub_nat,top_inf_eq]
    exact le_iSup (fun x => val (real v x) f) (fun i => g ⟨i⟩)
  · refine iSup_le fun x => le_iSup_of_le (fun i : ULift Nat => x i.down) ?_
    rw [sub_nat,top_inf_eq]
    exact le_rfl

@[simp] theorem nat_bit (x : RealB B) (i : Nat) : (of_nat i ∈ᴮ nomega x) = x i := by
  rw [mem_unfold]
  change (⨆ j : ULift Nat, x j.down ⊓ (of_nat i =ᴮ of_nat j.down)) = x i
  apply le_antisymm
  · apply iSup_le
    intro j
    by_cases h : i = j.down
    · subst i; exact inf_le_left
    · rw [of_nat_inj' h]; simp
  · refine le_iSup_of_le (ULift.up i) ?_
    simp [bv_eq_refl]

@[simp] theorem real_eq (x y : RealB B) :
    (nomega x =ᴮ nomega y) = (x ≈ᵣ y) := by
  apply ba_ext
  intro p
  constructor
  · intro h
    apply same_iff.mpr
    intro i q l
    rw [← nat_bit x i,← nat_bit y i]
    have h0 : q ≤ (of_nat i =ᴮ of_nat i) := by simp [bv_eq_refl]
    exact ⟨mem_congr h0 (l.trans h),mem_congr h0 (bv_symm (l.trans h))⟩
  · intro h
    rw [bv_eq_unfold]
    apply le_inf <;> apply le_iInf <;> intro i
    · change p ≤ (x i.down ⇒ᵇ (of_nat i.down ∈ᴮ nomega y))
      rw [nat_bit]
      exact (le_iInf_iff.mp h i.down).trans inf_le_left
    · change p ≤ (y i.down ⇒ᵇ (of_nat i.down ∈ᴮ nomega x))
      rw [nat_bit]
      exact (le_iInf_iff.mp h i.down).trans inf_le_right

/-- Ordered-pair membership, restricted to reals, is an extensional binary relation. -/
def fromSet (s : bSet B) : RelB B where
  val x y := pair (nomega x) (nomega y) ∈ᴮ s
  move := by
    intro p x y u w a b h
    rw [← real_eq] at a b
    exact mem_congr (pair_congr a b) (by rw [bv_eq_refl]; exact le_top) h

def asSet (R : RelB B) : bSet B :=
  bSet.mk (RealB B × RealB B)
    (fun z => pair (nomega z.1) (nomega z.2)) (fun z => R z.1 z.2)

theorem from_as (R : RelB B) : fromSet (asSet R) = R := by
  have h (x y : RealB B) : fromSet (asSet R) x y = R x y := by
    change (pair (nomega x) (nomega y) ∈ᴮ asSet R) = R x y
    rw [mem_unfold]
    apply le_antisymm
    · apply iSup_le
      rintro ⟨u,w⟩
      change R u w ⊓ (pair (nomega x) (nomega y) =ᴮ pair (nomega u) (nomega w)) ≤ R x y
      apply R.move _ _ inf_le_left
      · rw [← real_eq]
        exact bv_symm (pair_eq_pair_iff.mp inf_le_right).1
      · rw [← real_eq]
        exact bv_symm (pair_eq_pair_iff.mp inf_le_right).2
    · refine le_iSup_of_le (x,y) (le_inf le_rfl ?_)
      change R x y ≤ (pair (nomega x) (nomega y) =ᴮ pair (nomega x) (nomega y))
      rw [bv_eq_refl]; exact le_top
  have hv : (fromSet (asSet R)).val = R.val := funext fun x => funext fun y => h x y
  generalize fromSet (asSet R) = T at *
  cases T; cases R
  dsimp at hv
  cases hv; rfl

lemma rel_all (g : RelB B → B) : (⨅ s, g (fromSet s)) = ⨅ R, g R := by
  apply le_antisymm
  · refine le_iInf fun R => iInf_le_of_le (asSet R) ?_
    rw [from_as]
  · exact le_iInf fun s => iInf_le g (fromSet s)

lemma rel_ex (g : RelB B → B) : (⨆ s, g (fromSet s)) = ⨆ R, g R := by
  apply le_antisymm
  · exact iSup_le fun s => le_iSup g (fromSet s)
  · refine iSup_le fun R => le_iSup_of_le (asSet R) ?_
    rw [from_as]

end Sacks.Syntax
