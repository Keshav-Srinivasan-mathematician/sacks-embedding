import Sacks.SetGraphs

/-!
# The individual ZF axioms in the pure language

Infinity asks for an inductive set. In the interpretation of the conjecture
the natural numbers will be specified by the stronger formula for the least
inductive set. Separation, replacement and choice are handled separately.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Pure
open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def extensionality : sentence L :=
  bd_all (bd_all (bd_imp (bd_all (bd_biimp (mem z t₂) (mem z s))) (bd_equal s z)))

def emptySet : sentence L := bd_ex (isEmpty z)
def pairing : sentence L := bd_all (bd_all (bd_ex (two z t₂ s)))
def unionSet : sentence L := bd_all (bd_ex (isUnion z s))
def powerSet : sentence L := bd_all (bd_ex (isPower z s))
def infinity : sentence L := bd_ex (inductiveSet z)

def foundation : sentence L :=
  bd_all (bd_imp (bd_not (isEmpty z))
    (bd_ex (bd_and (mem z s) (bd_all (bd_imp (mem z t₂) (bd_not (mem z s)))))))

variable (B : Type) [NontrivialCompleteBooleanAlgebra B]

theorem model_extensionality : ⊤ ⊩[U B] extensionality := by
  change ⊤ ≤ val (B:=B) .nil extensionality
  simp only [extensionality,val_all,val_imp,val_bi,val_mem,val_eq,t₂,s,tm_z,tm_up,coext]
  exact le_iInf fun _ => le_iInf fun _ => imp_intro fun _ _ _ h => h

theorem model_empty : ⊤ ⊩[U B] emptySet := by
  change ⊤ ≤ val (B:=B) .nil emptySet
  simp only [emptySet,val_ex,val_empty,tm_z]
  exact le_iSup_of_le ∅ bv_refl

theorem model_pairing : ⊤ ⊩[U B] pairing := by
  change ⊤ ≤ val (B:=B) .nil pairing
  simp only [pairing,val_all,val_ex,val_two,t₂,s,tm_z,tm_up]
  exact le_iInf fun x => le_iInf fun y => le_iSup_of_le ({x,y} : bSet B) bv_refl

theorem model_union : ⊤ ⊩[U B] unionSet := by
  change ⊤ ≤ val (B:=B) .nil unionSet
  simp only [unionSet,val_all,val_ex,val_union,s,tm_z,tm_up]
  exact le_iInf fun x => le_iSup_of_le (bv_union x) bv_refl

theorem model_power : ⊤ ⊩[U B] powerSet := by
  change ⊤ ≤ val (B:=B) .nil powerSet
  simp only [powerSet,val_all,val_ex,val_power,s,tm_z,tm_up]
  exact le_iInf fun x => le_iSup_of_le (bv_powerset x) bv_refl

theorem model_infinity : ⊤ ⊩[U B] infinity := by
  change ⊤ ≤ val (B:=B) .nil infinity
  simp only [infinity,val_ex,val_inductive,tm_z]
  exact le_iSup_of_le bSet.omega ind_omega

theorem model_foundation : ⊤ ⊩[U B] foundation := by
  change ⊤ ≤ val (B:=B) .nil foundation
  simp only [foundation,val_all,val_imp,val_not,val_empty,val_ex,val_and,val_mem,t₂,s,tm_z,tm_up]
  exact le_iInf fun x => imp_intro fun _ _ _ h => bSet_axiom_of_regularity x h

end Sacks.Pure
