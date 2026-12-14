import Sacks.Boolean
import Flypitch4.RegularOpenAlgebra

/-! Regular open completion of a preorder and the density calculus used for
both forcings. Smaller elements are stronger. We do not require separativity. -/
noncomputable section
namespace Sacks

open Flypitch Flypitch.Regular

@[reducible] def downTopology (P : Type) [Preorder P] : TopologicalSpace P where
  IsOpen := IsLowerSet
  isOpen_univ := isLowerSet_univ
  isOpen_inter _ _ := IsLowerSet.inter
  isOpen_sUnion _ := isLowerSet_sUnion

abbrev RO (P : Type) [Preorder P] := @RegularOpens P (downTopology P)

variable {P : Type} [Preorder P] {p q : P} {a b : RO P}

section
attribute [local instance] downTopology

def cone (p : P) : RO P := ⟨(Set.Iic p)ᵖᵖ, isRegularOpen_p_p⟩

theorem cone_self (p : P) : p ∈ (cone p).val :=
  in_p_p_of_open (S:=Set.Iic p) (isLowerSet_Iic p) (show p ≤ p from le_rfl)

theorem downward (a : RO P) : IsLowerSet a.val :=
  isOpen_of_p_p (regular_iff_p_p.mp a.property)

theorem cone_iff : cone p ≤ a ↔ p ∈ a.val :=
  ⟨fun h => h (cone_self p), fun h =>
    isRegularOpen_stable_subset a.property fun _ h' => downward a h' h⟩

theorem cone_ne (p : P) : cone p ≠ ⊥ := by
  intro h
  have t := cone_self p
  rw [h] at t
  exact t

theorem cone_mono (h : q ≤ p) : cone q ≤ cone p :=
  cone_iff.mpr (downward _ h (cone_self p))

theorem ro_dense (h : a ≠ ⊥) : ∃ p, cone p ≤ a := by
  by_contra! bad
  exact h (RegularOpens.ext (Set.eq_empty_of_forall_notMem fun p hp =>
    bad p (cone_iff.mpr hp)))

theorem cone_below {r : P} (h : cone r ≤ cone p) : ∃ q ≤ p, q ≤ r := by
  have u : r ∈ (Set.Iic p)ᵖᵖ := cone_iff.mp h
  rw [p_p_eq_int_cl] at u
  obtain ⟨q,l,t⟩ := mem_closure_iff.mp (interior_subset u)
    (Set.Iic r) (isLowerSet_Iic r) (Set.mem_Iic.mpr le_rfl)
  exact ⟨q,t,l⟩

theorem cone_refine (hn : a ≠ ⊥) (h : a ≤ cone p) :
    ∃ q ≤ p, cone q ≤ a := by
  obtain ⟨r,hr⟩ := ro_dense hn
  obtain ⟨q,t,l⟩ := cone_below (hr.trans h)
  exact ⟨q,t,(cone_mono l).trans hr⟩

end

theorem cone_force (h : ∀ q ≤ p, ∃ r ≤ q, cone r ≤ a) : cone p ≤ a := by
  apply force_dense
  intro b hb bn
  obtain ⟨q,l,u⟩ := cone_refine bn hb
  obtain ⟨r,t,v⟩ := h q l
  exact ⟨_,(cone_mono t).trans u,cone_ne r,v⟩

theorem cone_forall (h : ∀ p : P, cone p ≤ a) : ⊤ ≤ a := by
  apply force_dense
  intro b _ bn
  obtain ⟨p,l⟩ := ro_dense bn
  exact ⟨_,l,cone_ne _,h p⟩

theorem cone_le (h : ∀ p, cone p ≤ a → cone p ≤ b) : a ≤ b := by
  apply force_dense
  intro c hc cn
  obtain ⟨p,l⟩ := ro_dense cn
  exact ⟨_,l,cone_ne _,h p (l.trans hc)⟩

theorem cone_pick {ι : Sort*} {f : ι → RO P} (h : cone p ≤ ⨆ i, f i) :
    ∃ q ≤ p, ∃ i, cone q ≤ f i := by
  obtain ⟨i,b,l,bn,v⟩ := pickB (cone_ne _) h
  obtain ⟨q,k,u⟩ := cone_refine bn l
  exact ⟨q,k,i,u.trans v⟩

theorem cone_decide (a : RO P) (p : P) :
    ∃ q ≤ p, cone q ≤ a ∨ cone q ≤ aᶜ := by
  obtain ⟨b,l,bn,v⟩ := caseB a (cone_ne p)
  obtain ⟨q,k,u⟩ := cone_refine bn l
  exact ⟨q,k,v.imp u.trans u.trans⟩

theorem cone_bit (a : RO P) (p : P) : ∃ q ≤ p, ∃ v, cone q ≤ lit a v := by
  obtain ⟨b,l,bn,v,t⟩ := choose_bit a (cone_ne p)
  obtain ⟨q,k,u⟩ := cone_refine bn l
  exact ⟨q,k,v,u.trans t⟩

theorem cone_not (h : ∀ q ≤ p, ¬cone q ≤ a) : cone p ≤ aᶜ := by
  apply notB_intro
  intro b hb bn v
  obtain ⟨q,k,u⟩ := cone_refine bn hb
  exact h q k (u.trans v)

theorem cone_imp (h : ∀ q ≤ p, cone q ≤ a → cone q ≤ b) :
    cone p ≤ (a ⇒ᵇ b) := by
  apply imp_intro
  intro c hc cn v
  apply force_dense
  intro d hd dn
  obtain ⟨q,k,u⟩ := cone_refine dn (hd.trans hc)
  exact ⟨_,u,cone_ne q,h q k (u.trans (hd.trans v))⟩

theorem cone_equiv (h : ∀ q ≤ p, (cone q ≤ a ↔ cone q ≤ b)) :
    cone p ≤ (a ↔ᵇ b) :=
  le_inf (cone_imp fun q l => (h q l).mp) (cone_imp fun q l => (h q l).mpr)

theorem compatible {c : RO P} (cn : c ≠ ⊥) (h : c ≤ cone p) (g : c ≤ cone q) :
    ∃ r ≤ p, r ≤ q ∧ cone r ≤ c := by
  obtain ⟨s,l,t⟩ := cone_refine cn h
  obtain ⟨r,k,u⟩ := cone_below (t.trans g)
  exact ⟨r,u.trans l,k,(cone_mono u).trans t⟩

end Sacks
