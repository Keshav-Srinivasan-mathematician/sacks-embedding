import Sacks.Blocks

/-!
# Cardinal preservation for the product

A name for a map between two ground index sets gives one Boolean value
per pair of indices. We prove there is no surjection from a smaller set.
For a countable domain, fusion bounds the range on a stronger condition.
For large targets, the chain condition bounds each possible image. With
CH in the ground universe these two cases cover all infinite cardinals.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Cardinal Classical

variable {B A D : Type} [CompleteBooleanAlgebra B] {p : B} {F : A → D → B}

structure PartialOnto (p : B) (F : A → D → B) : Prop where
  unique : ∀ a d e, ∀ q ≤ p, q ≠ ⊥ → q ≤ F a d → q ≤ F a e → d = e
  onto : ∀ d, p ≤ ⨆ a, F a d

structure MapsOnto (p : B) (F : A → D → B) : Prop extends PartialOnto p F where
  total : ∀ a, p ≤ ⨆ d, F a d

theorem MapsOnto.finite_source [Finite A] (h : MapsOnto p F) (n : p ≠ ⊥) : #D ≤ #A := by
  obtain ⟨q,l,qn,g⟩ := finite_refine n (fun a r => ∃ d, r ≤ F a d)
    (fun _ _ _ k v => by obtain ⟨d,v⟩ := v; exact ⟨_,k.trans v⟩)
    (fun a _ k m => by
      obtain ⟨d,r,j,rn,v⟩ := pickB m (k.trans (h.total a))
      exact ⟨r,j,rn,d,v⟩)
  choose f hf using g
  apply mk_le_of_surjective (f:=f)
  intro d
  obtain ⟨a,r,k,rn,t⟩ := pickB qn (l.trans (h.onto d))
  exact ⟨a,h.unique a _ _ r (k.trans l) rn (k.trans (hf a)) t⟩

namespace Cond

variable {I : Type}

theorem finite_values {g : World I → D} {S : Set I} (h : Depends S g) :
    (Set.range g).Finite := by
  obtain ⟨K,n,_,d⟩ := h
  obtain ⟨C,_,covers⟩ := corners K n Set.univ
  apply (C.finite_toSet.image g).subset
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,b,e⟩ := covers x (Set.mem_univ _)
  exact ⟨y,b,(d x y e).symm⟩

theorem read_value {p t : Cond I} {G : Nat → D → BA I} (r : Reading p G)
    (l : t ≤ p) (i : Nat) : ∃ u ≤ t, cone u ≤ G i (r.f t.point i) := by
  obtain ⟨K,k,_,g⟩ := r.dep i
  have m := narrow_le t.inside K k
  exact ⟨_,m,r.sound i _ (m.trans l) _ (fun y h => (g t.point y (narrowed h)).symm)⟩

variable {b : BA I} {G : A → D → BA I}

theorem countable_target [Countable A] [Nonempty A] [Nonempty D] (h : MapsOnto b G)
    (n : b ≠ ⊥) : Countable D := by
  obtain ⟨f,hf⟩ := exists_surjective_nat A
  obtain ⟨p,l⟩ := ro_dense n
  obtain ⟨q,k,⟨r⟩⟩ := reading p (fun i => G (f i)) (fun _ => l.trans (h.total _))
  have c := Set.countable_iUnion (fun i => (finite_values (r.dep i)).countable)
  apply Set.countable_univ_iff.mp
  apply c.mono
  intro d _
  have e := (cone_mono k).trans l
  obtain ⟨t,m,a,w⟩ := cone_pick (e.trans (h.onto d))
  obtain ⟨i,rfl⟩ := hf a
  obtain ⟨u,j,v⟩ := read_value r m i
  exact Set.mem_iUnion.mpr ⟨i,t.point,h.unique _ _ _ _ ((cone_mono (j.trans m)).trans e)
    (cone_ne u) v ((cone_mono j).trans w)⟩

/-- Every antichain in the complete algebra has size at most the ground continuum. -/
theorem chain_condition (a : D → BA I) (nonzero : ∀ i, a i ≠ ⊥)
    (disj : ∀ i j, i ≠ j → a i ⊓ a j = ⊥) : #D ≤ continuum := by
  apply le_of_not_gt
  intro large
  choose f hf using fun i => ro_dense (nonzero i)
  obtain ⟨s,inj,p,l⟩ := common_large large f
  have h := le_inf ((cone_mono (l 0)).trans (hf _)) ((cone_mono (l 1)).trans (hf _))
  rw [disj _ _ (inj.ne (by decide))] at h
  exact cone_ne p (bot_unique h)

theorem large_target (h : PartialOnto b G) (n : b ≠ ⊥) :
    #D ≤ max #A continuum := by
  let H := fun a => {d | b ⊓ G a d ≠ ⊥}
  have bd (a) : #(H a) ≤ continuum := by
    apply chain_condition (fun d : H a => b ⊓ G a d.val) (fun d => d.property)
    intro x y ne
    by_contra bad
    exact ne (Subtype.ext (h.unique a _ _ _ (inf_le_left.trans inf_le_left)
      bad (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
  have all : (Set.univ : Set D) ⊆ ⋃ a, H a := by
    intro d _
    obtain ⟨a,r,k,m,w⟩ := pickB n (h.onto d)
    exact Set.mem_iUnion.mpr ⟨a,subzero m (le_inf k w)⟩
  have e := (mk_le_mk_of_subset all).trans (mk_iUnion_le H)
  rw [mk_univ] at e
  have big := count_cont.trans (le_max_right #A continuum)
  exact e.trans ((mul_le_mul' (le_max_left ..) ((ciSup_le' bd).trans (le_max_right ..))).trans
    (mul_eq_self big).le)

theorem preserve (ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1)
    (h : MapsOnto b G) (n : b ≠ ⊥) : #D ≤ #A := by
  rcases lt_or_ge #A ℵ₀ with small|big
  · have := mk_lt_aleph0_iff.mp small
    exact h.finite_source n
  rcases lt_or_ge #A continuum with low|high
  · rw [cont_eq,ch,lt_aleph_one_iff] at low
    have := mk_le_aleph0_iff.mp low
    have := infinite_iff.mpr big
    cases isEmpty_or_nonempty D with
    | inl d => simp
    | inr d =>
      have := countable_target h n
      exact mk_le_aleph0.trans big
  exact (large_target h.toPartialOnto n).trans (max_le le_rfl high)

end Cond
end Sacks
