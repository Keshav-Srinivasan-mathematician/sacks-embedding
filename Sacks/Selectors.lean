import Sacks.SetGraphs

/-!
# Choice functions

A name may list the same input on several indices whose Boolean weights
overlap. Restrict each index to the part on which it is the first occurrence
of that input in a fixed external well-order. Then use the maximum principle
to choose an output separately at each index. This gives an actual name for
a functional graph in the Boolean universe.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def hasPair (g x y : T n) : F n := bd_ex (bd_and (isPair z (up x) (up y)) (mem z (up g)))

@[simp] theorem val_hasPair (v : Env B n) (g x y : T n) :
    val v (hasPair g x y) = (pair (tm v x) (tm v y) ∈ᴮ tm v g) := by
  simp only [hasPair,val_ex,val_and,val_pair,val_mem,tm_z,tm_up]
  exact subst_ex _ _ B_ext_mem_left

/-- Every member of g has the form (x,y) with x ∈ A and y ∈ x.
For each x ∈ A there is a unique y with (x,y) ∈ g. -/
def selects (A g : T n) : F n :=
  bd_and
    (bd_all (bd_imp (mem z (up g)) (bd_ex (bd_ex
      (bd_and (isPair t₂ s z) (bd_and (mem s (up (up (up A)))) (mem z s)))))))
    (bd_all (bd_imp (mem z (up A)) (bd_ex (bd_and (hasPair (up (up g)) s z)
      (bd_all (bd_imp (hasPair (up (up (up g))) t₂ z) (bd_equal z s)))))))

def choice : sentence L :=
  bd_all (bd_imp (bd_all (bd_imp (mem z s) (bd_ex (mem z s))))
    (bd_ex (selects s z)))

variable (A : bSet B)

def first (i : A.type) : B :=
  A.bval i ⊓ ⨅ j, ⨅ _ : WellOrderingRel j i, (A.bval j ⊓ (A.func i =ᴮ A.func j))ᶜ

theorem index_mem (i : A.type) : A.bval i ≤ (A.func i ∈ᴮ A) := by
  rw [mem_unfold]
  exact le_iSup_of_le i (le_inf le_rfl bv_refl)

theorem occurrence {x : bSet B} {p : B} (pn : p ≠ ⊥) (h : p ≤ (x ∈ᴮ A)) :
    ∃ i, ∃ r ≤ p, r ≠ ⊥ ∧ r ≤ first A i ∧ r ≤ (x =ᴮ A.func i) := by
  let D : Set A.type := {i | ∃ r ≤ p, r ≠ ⊥ ∧ r ≤ A.bval i ⊓ (x =ᴮ A.func i)}
  rw [mem_unfold] at h
  have ne : D.Nonempty := pickB pn h
  obtain ⟨i,⟨r,l,n,g⟩,minimal⟩ := IsWellFounded.wf.has_min (r:=WellOrderingRel) D ne
  refine ⟨i,r,l,n,le_inf (g.trans inf_le_left) (le_iInf fun j => le_iInf fun a =>
    notB_intro fun q k m b => minimal j ⟨q,k.trans l,m,le_inf (b.trans inf_le_left)
      (bv_trans (k.trans (g.trans inf_le_right)) (b.trans inf_le_right))⟩ a),g.trans inf_le_right⟩

theorem earliest {i j : A.type} {p : B} (pn : p ≠ ⊥)
    (u : p ≤ first A i) (v : p ≤ A.bval j) (e : p ≤ (A.func i =ᴮ A.func j)) :
    ¬ WellOrderingRel j i :=
  fun a => impossible pn (le_inf v e)
    (le_iInf_iff.mp (le_iInf_iff.mp (u.trans inf_le_right) j) a)

theorem unique_index {i j : A.type} {p : B} (pn : p ≠ ⊥)
    (u : p ≤ first A i) (v : p ≤ first A j) (e : p ≤ (A.func i =ᴮ A.func j)) : i = j :=
  Std.Trichotomous.trichotomous i j
    (earliest A pn v (u.trans inf_le_left) (bv_symm e)) (earliest A pn u (v.trans inf_le_left) e)

def graphOf (f : A.type → bSet B) : bSet B :=
  bSet.mk A.type (fun i => pair (A.func i) (f i)) (first A)

theorem output_unique (f : A.type → bSet B) {i : A.type} {x y : bSet B} {p : B}
    (h : p ≤ first A i) (e : p ≤ (x =ᴮ A.func i)) (a : p ≤ (pair x y ∈ᴮ graphOf A f)) :
    p ≤ (y =ᴮ f i) := by
  rw [mem_unfold] at a
  apply force_dense
  intro q l n
  obtain ⟨j,r,k,m,b⟩ := pickB n (l.trans a)
  have g : r ≤ (pair x y =ᴮ pair (A.func j) (f j)) := b.trans inf_le_right
  obtain ⟨u,v⟩ := pair_eq_pair_iff.mp g
  have eq : i = j := unique_index A m ((k.trans l).trans h) (b.trans inf_le_left)
    (bv_trans ((k.trans l).trans (bv_symm e)) u)
  exact ⟨r,k,m,eq.symm ▸ v⟩

def isChoice (g : bSet B) : B :=
  (⨅ a, ((a ∈ᴮ g) ⇒ᵇ ⨆ x, ⨆ y, (a =ᴮ pair x y) ⊓ ((x ∈ᴮ A) ⊓ (y ∈ᴮ x)))) ⊓
  (⨅ x, ((x ∈ᴮ A) ⇒ᵇ ⨆ y, (pair x y ∈ᴮ g) ⊓ ⨅ b, ((pair x b ∈ᴮ g) ⇒ᵇ (b =ᴮ y))))

theorem choose {p : B} (h : p ≤ ⨅ x, ((x ∈ᴮ A) ⇒ᵇ ⨆ y, (y ∈ᴮ x))) :
    p ≤ ⨆ g, isChoice A g := by
  choose f hf using (fun i : A.type => maximum_principle
    (fun y => y ∈ᴮ A.func i) B_ext_mem_left)
  refine le_iSup_of_le (graphOf A f) (le_inf
    (le_iInf fun a => imp_intro fun q l _ b => ?_)
    (le_iInf fun x => imp_intro fun q _ _ b => ?_))
  · rw [mem_unfold] at b
    apply force_iSup
    intro r k m
    obtain ⟨i,t,j,tn,v⟩ := pickB m (k.trans b)
    have w : t ≤ (A.func i ∈ᴮ A) := (v.trans inf_le_left).trans (inf_le_left.trans (index_mem A i))
    have a' := mpB (((j.trans k).trans l).trans (le_iInf_iff.mp h (A.func i))) w
    rw [hf] at a'
    exact ⟨A.func i,t,j,tn,le_iSup_of_le (f i) (le_inf (v.trans inf_le_right) (le_inf w a'))⟩
  · apply force_iSup
    intro r k m
    obtain ⟨i,t,j,tn,w,e⟩ := occurrence A m (k.trans b)
    refine ⟨f i,t,j,tn,le_inf ?_ (le_iInf fun y => imp_intro fun u d _ g =>
      output_unique A f (d.trans w) (d.trans e) g)⟩
    rw [mem_unfold]
    exact le_iSup_of_le i (le_inf w (pair_congr e bv_refl))

theorem model_choice (B : Type) [NontrivialCompleteBooleanAlgebra B] : ⊤ ⊩[U B] choice := by
  change ⊤ ≤ val (B:=B) .nil choice
  simp only [choice,selects,val_all,val_imp,val_mem,val_ex,val_and,val_pair,val_hasPair,val_eq,
    t₂,s,tm_z,tm_up]
  exact le_iInf fun X => imp_intro fun _ _ _ h => choose X h

end Sacks.Pure
