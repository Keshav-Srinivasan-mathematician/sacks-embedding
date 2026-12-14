import Sacks.Preservation

/-!
# Counting the reals of the product model

Code a continuous reading by a sequence of finite tests on lists of
coordinates. There are at most κ such codes for κ = (2^ℵ₀)⁺. Each code
defines a name for a real. Fusion gives local equality of any real name
to one in the list.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Cardinal Classical

namespace Codes

/-- A digit can be read from finitely many prefixes. -/
abbrev Digit (I : Type) := List I × Nat × (List Word → Bool)
abbrev Code (I : Type) := Nat → Digit I

variable {I : Type}

def run (d : Digit I) (x : World I) := d.2.2 (d.1.map fun i => start (x i) d.2.1)

theorem capture {S : Set I} {f : World I → Bool} (h : Cond.Depends S f) :
    ∃ d : Digit I, ∀ x, run d x = f x := by
  obtain ⟨K,m,_,g⟩ := h
  let part (x : World I) := K.toList.map (fun i => start (x i) m)
  let test (l : List Word) := decide (∃ x, part x = l ∧ f x = true)
  refine ⟨(K.toList,m,test),fun x => ?_⟩
  change test (part x) = f x
  apply Bool.eq_iff_iff.mpr
  rw [show test (part x) = true ↔ _ from decide_eq_true_iff]
  refine ⟨?_,fun hx => ⟨x,rfl,hx⟩⟩
  rintro ⟨y,e,a⟩
  refine (g x y ?_).trans a
  intro i hi n hn
  have v := List.map_inj_left.mp e i (Finset.mem_toList.mpr hi)
  rw [← start_at (x i) m n hn,← v,start_at _ _ _ hn]

theorem stable (d : Digit I) {x y : World I}
    (h : Cond.Close d.1.toFinset d.2.1 x y) : run d x = run d y := by
  unfold run
  exact congrArg d.2.2 (List.map_inj_left.mpr fun i hi =>
    start_eq (h i (List.mem_toFinset.mpr hi)))

def decodeBit (d : Digit I) : Cond.BA I :=
  ⨆ p : Cond I, ⨆ _ : ∀ x, p.In x → run d x = true, cone p

theorem decoded (p : Cond I) (d : Digit I) :
    cone p ≤ decodeBit d ↔ ∀ x, p.In x → run d x = true := by
  constructor
  · intro g x hx
    let t := p.narrow x hx d.1.toFinset d.2.1
    have l : t ≤ p := Cond.narrow_le hx _ _
    obtain ⟨q,k,s,b⟩ := cone_pick ((cone_mono l).trans g)
    obtain ⟨r,u,v,w⟩ := cone_pick b
    obtain ⟨a,j,i⟩ := cone_below w
    have h : t.In a.point := a.inside.mono ((i.trans u).trans k)
    exact (stable d (Cond.narrowed h)).trans (v _ (a.inside.mono j))
  exact fun h => le_iSup_of_le p (le_iSup_of_le h le_rfl)

def decode (c : Code I) : RealB (Cond.BA I) := fun n => decodeBit (c n)

theorem cover (x : RealB (Cond.BA I)) : ⊤ ≤ ⨆ c : Code I, (x ≈ᵣ decode c) := by
  apply cone_forall
  intro p
  apply cone_force
  intro q _
  obtain ⟨r,l,⟨a⟩⟩ := Cond.real_read q x
  choose c f using fun n => capture (a.dep n)
  refine ⟨r,l,le_iSup_of_le c (le_iInf fun n => cone_equiv fun u k => ?_)⟩
  have h := a.force_bit k n true
  rw [lit_true] at h
  rw [decode,h,decoded]
  simp only [f]

/-- Every countable family of labels is bounded. -/
theorem initial (i : Labels) : #(Set.Iio i) ≤ continuum := by
  have h := Ordinal.typein_lt_type (α:=(Order.succ continuum).ord.ToType) (· < ·) i
  rw [Ordinal.type_toType,lt_ord,Order.lt_succ_iff,Ordinal.card_typein] at h
  exact h

theorem bounded (f : Nat → Labels) : ∃ i, ∀ n, f n < i := by
  by_contra! h
  have small (i : Labels) : #(Set.Iic i) ≤ continuum := by
    rw [← Set.Iio_insert]
    exact mk_insert_le.trans (sum_cont _ _ (initial i) (one_le_aleph0.trans count_cont))
  have cover : (Set.univ : Set Labels) ⊆ ⋃ n, Set.Iic (f n) := by
    intro i _
    obtain ⟨n,k⟩ := h i
    exact Set.mem_iUnion.mpr ⟨n,k⟩
  have e := (mk_le_mk_of_subset cover).trans
    (small_iUnion (small_countable Nat) (fun n => small (f n)))
  rw [mk_univ] at e
  exact many_labels.not_ge e

theorem sequences : #(Nat → Labels) ≤ #Labels := by
  let G (i : Labels) (x : Nat → Set.Iio i) : Nat → Labels := fun n => (x n).val
  have bd (i) : #(Set.range (G i)) ≤ #Labels :=
    mk_range_le.trans ((small_fun (initial i)).trans many_labels.le)
  have cover : (Set.univ : Set (Nat → Labels)) ⊆ ⋃ i, Set.range (G i) := by
    intro f _
    obtain ⟨i,g⟩ := bounded f
    exact Set.mem_iUnion.mpr ⟨i,(fun n => ⟨f n,g n⟩),rfl⟩
  have e := (mk_le_mk_of_subset cover).trans (mk_iUnion_le _)
  rw [mk_univ] at e
  exact e.trans ((mul_le_mul' le_rfl (ciSup_le' bd)).trans
    (mul_eq_self (count_cont.trans many_labels.le)).le)

theorem index : #Idx = #Labels := by rw [index_size,Labels,mk_ord_toType]

theorem digits : #(Digit Idx) ≤ #Labels := by
  have i := count_cont.trans many_labels.le
  have := infinite_iff.mpr (i.trans index.ge)
  have little : #(Nat × (List Word → Bool)) ≤ #Labels :=
    (small_prod (small_countable Nat) (small_fun (small_countable Bool))).trans many_labels.le
  rw [Digit,mk_prod,lift_id,lift_id,mk_list_eq_mk,index]
  exact (mul_le_mul' le_rfl little).trans (mul_eq_self i).le

theorem codes : #(Code Idx) ≤ #Idx := by
  rw [index,Code,mk_arrow,lift_id,lift_id]
  apply (power_le_power_right digits).trans
  simpa only [mk_arrow,lift_id] using sequences

theorem list_reals : ∃ f : Idx → RealB (Cond.BA Idx),
    ∀ x, ⊤ ≤ ⨆ i, (x ≈ᵣ f i) := by
  obtain ⟨e⟩ := (le_def (Code Idx) Idx).mp codes
  let f := Function.extend e decode (fun _ _ => ⊥)
  refine ⟨f,fun x => (cover x).trans (iSup_le fun c => le_iSup_of_le (e c) ?_)⟩
  rw [show f (e c) = decode c from e.injective.extend_apply _ _ _]

theorem no_shorter {A : Type} (f : A → RealB (Cond.BA Idx)) {p : Cond.BA Idx}
    (n : p ≠ ⊥) (h : ∀ x, p ≤ ⨆ a, (x ≈ᵣ f a)) : #Idx ≤ #A := by
  let G : A → Idx → Cond.BA Idx := fun a i => Cond.coord i ≈ᵣ f a
  have sur : PartialOnto p G := by
    refine ⟨?_,fun i => h (Cond.coord i)⟩
    intro a i j q _ qn u v
    by_contra ne
    exact impossible qn (same_trans u (same_symm v)) (le_top.trans (Cond.coord_sep i j ne))
  exact (le_max_iff.mp (Cond.large_target sur n)).resolve_right
    (not_le.mpr (many_labels.trans_eq index.symm))

/-- The size and preservation statements are expressed directly with
Boolean-valued functions. No hypothesis about the existence of a generic
filter, or about the behavior of cardinals, occurs on the left. -/
theorem size_of_CH (ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1) :
    #Idx = ℵ_ 2 ∧
    (∀ {A D : Type} {p : Cond.BA Idx} {g : A → D → Cond.BA Idx},
      MapsOnto p g → p ≠ ⊥ → #D ≤ #A) ∧
    (∀ i j : Idx, i ≠ j → ⊤ ≤ (Cond.coord i ≈ᵣ Cond.coord j)ᶜ) ∧
    (∃ f : Idx → RealB (Cond.BA Idx), ∀ x, ⊤ ≤ ⨆ i, (x ≈ᵣ f i)) ∧
    (∀ {A : Type} (f : A → RealB (Cond.BA Idx)) {p : Cond.BA Idx},
      p ≠ ⊥ → (∀ x, p ≤ ⨆ i, (x ≈ᵣ f i)) → ℵ_ 2 ≤ #A) := by
  refine ⟨index_size_of_CH ch,fun h n => Cond.preserve ch h n,Cond.coord_sep,
    list_reals,?_⟩
  intro A f p n h
  exact (index_size_of_CH ch).ge.trans (no_shorter f n h)

end Codes
end Sacks
