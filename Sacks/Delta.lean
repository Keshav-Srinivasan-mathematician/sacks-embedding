import Sacks.Core
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Zorn
import Mathlib.Logic.Equiv.List

/-! Countable supports and the delta-system lemma at the successor
of the continuum. Everything is in the ground universe. In particular
we make no assumption about the size or cofinality of the continuum. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Cardinal Classical

abbrev continuum : Cardinal.{0} := #Bits

theorem cont_eq : continuum = 2 ^ ℵ₀ := by
  simp [continuum, Bits]

theorem count_cont : ℵ₀ ≤ continuum := by
  rw [cont_eq]
  exact (cantor _).le

theorem mul_cont (a b : Cardinal.{0}) (u : a ≤ continuum) (v : b ≤ continuum) :
    a * b ≤ continuum :=
  (mul_le_mul' u v).trans (mul_eq_self count_cont).le

theorem sum_cont (a b : Cardinal.{0}) (u : a ≤ continuum) (v : b ≤ continuum) :
    a + b ≤ continuum := by
  apply (add_le_add u v).trans
  rw [add_eq_max count_cont, max_self]

theorem small_countable (A : Type) [Countable A] : #A ≤ continuum :=
  mk_le_aleph0.trans count_cont

theorem small_prod {A B : Type} (u : #A ≤ continuum) (v : #B ≤ continuum) :
    #(A × B) ≤ continuum := by
  simpa only [mk_prod, lift_id] using mul_cont _ _ u v

theorem small_fun {A B : Type} [Countable A] (v : #B ≤ continuum) :
    #(A → B) ≤ continuum := by
  rw [mk_arrow,lift_id,lift_id]
  refine (power_le_power_right v).trans ?_
  rw [cont_eq,← power_mul]
  apply power_le_power_left two_ne_zero
  exact (mul_le_mul' le_rfl (mk_le_aleph0 (α:=A))).trans aleph0_mul_aleph0.le

theorem small_iUnion {A I : Type} {f : A → Set I}
    (m : #A ≤ continuum) (h : ∀ i, #(f i) ≤ continuum) : #(⋃ i, f i) ≤ continuum :=
  (mk_iUnion_le f).trans (mul_cont _ _ m (ciSup_le' h))

theorem small_biUnion {A I : Type} {s : Set A} {f : A → Set I}
    (m : #s ≤ continuum) (h : ∀ i ∈ s, #(f i) ≤ continuum) : #(⋃ i ∈ s, f i) ≤ continuum :=
  (mk_biUnion_le f s).trans (mul_cont _ _ m (ciSup_le' fun i => h i.val i.property))

theorem thin {A T : Type} (m : continuum < #A) (f : A → T) (h : #T ≤ continuum) :
    ∃ S : Set A, continuum < #S ∧ ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  by_contra! bad
  have u : (Set.univ : Set A) ⊆ ⋃ t : T, {i | f i = t} :=
    fun i _ => Set.mem_iUnion.mpr ⟨f i,rfl⟩
  have v (t : T) : #({i | f i = t} : Set A) ≤ continuum := by
    apply le_of_not_gt
    intro g
    obtain ⟨i,hi,j,hj,w⟩ := bad _ g
    exact w (Eq.trans hi (Eq.symm hj))
  exact m.not_ge (by simpa using (mk_le_mk_of_subset u).trans (small_iUnion h v))

theorem large_infinite {A : Type} (m : continuum < #A) : Infinite A :=
  aleph0_le_mk_iff.mp (count_cont.trans m.le)

theorem split_large {A : Type} (m : continuum < #A) :
    Nonempty ((A × Nat) ↪ A) := by
  apply (le_def ..).mp
  rw [mk_prod,lift_id,lift_id,mk_nat,mul_eq_max (count_cont.trans m.le) le_rfl,
    max_eq_left (count_cont.trans m.le)]

namespace Delta

abbrev Code := List Nat → Bool × Bits

theorem code_size : #Code ≤ continuum :=
  small_fun (small_prod (small_countable _) le_rfl)

variable {I A : Type} (H : Set I → Set I) (f : (s : Set I) → H s ↪ Bits)

/-- A real codes a countably branching well-founded derivation.
This lets us form a hull closed under countable subsets without a
cofinality computation. -/
inductive Derives : Code → I → Prop
  | leaf (t : Code) {x : I} (h : x ∈ H ∅) (e : t [] = (false,f ∅ ⟨x,h⟩)) : Derives t x
  | node (t : Code) (a : Nat → I) {x : I}
      (children : ∀ n, Derives (fun l => t (n::l)) (a n))
      (h : x ∈ H (Set.range a)) (e : t [] = (true,f _ ⟨x,h⟩)) : Derives t x

theorem unique {t : Code} {x y : I} (h : Derives H f t x) (g : Derives H f t y) :
    x = y := by
  induction h generalizing y with
  | leaf t h e =>
    cases g with
    | leaf _ _ w => exact congrArg Subtype.val ((f _).injective
        (Prod.mk.inj (e.symm.trans w)).2)
    | node _ _ _ _ w => simp [e] at w
  | node t a _ h e ih =>
    cases g with
    | leaf _ _ w => simp [e] at w
    | node _ b r k w =>
      have u : a = b := funext fun n => ih n (r n)
      subst b
      exact congrArg Subtype.val ((f _).injective (Prod.mk.inj (e.symm.trans w)).2)

theorem hull (size : ∀ s, #(H s) ≤ continuum) :
    ∃ M : Set I, #M ≤ continuum ∧
      ∀ s ⊆ M, s.Countable → H s ⊆ M := by
  let f (s : Set I) : H s ↪ Bits := Classical.choice ((le_def ..).mp (size s))
  let M := {x | ∃ t, Derives H f t x}
  refine ⟨M,?_,?_⟩
  · have h (x : M) : ∃ t, Derives H f t x := x.property
    choose g r using h
    have inj : Function.Injective g := by
      intro x y e
      exact Subtype.ext (unique H f (r x) (e.symm ▸ r y))
    exact (mk_le_of_injective inj).trans code_size
  · intro s u c x hx
    rcases s.eq_empty_or_nonempty with e|ne
    · subst s
      exact ⟨_,.leaf (fun _ => (false,f _ ⟨x,hx⟩)) hx rfl⟩
    obtain ⟨a,e⟩ := c.exists_eq_range ne
    subst s
    have h (n) : ∃ t, Derives H f t (a n) := u (Set.mem_range_self _)
    choose g r using h
    let t : Code := fun
      | [] => (true,f _ ⟨x,hx⟩)
      | n::l => g n l
    exact ⟨t,.node t a r hx rfl⟩

def Sun (F : A → Set I) (D : Set A) (r : Set I) : Prop :=
  (∀ i ∈ D, r ⊆ F i) ∧ D.Pairwise (fun i j => F i ∩ F j ⊆ r)

theorem maximal (F : A → Set I) (r : Set I) : ∃ D, Maximal (fun D => Sun F D r) D := by
  apply zorn_subset
  intro c h l
  refine ⟨⋃₀ c,⟨?_,(Set.pairwise_sUnion l.directedOn).mpr fun s hs => (h hs).2⟩,
    fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro i hi
  obtain ⟨s,hs,m⟩ := Set.mem_sUnion.mp hi
  exact (h hs).1 i m

/-- First version, for families whose union has size greater than the continuum. -/
theorem from_union (F : A → Set I) (ct : ∀ i, (F i).Countable)
    (big : continuum < #(⋃ i, F i)) :
    ∃ D : Set A, continuum < #D ∧ ∃ r, Sun F D r := by
  by_contra no
  choose D m using fun r => maximal F r
  let H (r) := ⋃ i ∈ D r, F i
  have size (r) : #(H r) ≤ continuum := by
    have t : #(D r) ≤ continuum := le_of_not_gt (fun b => no ⟨_,b,r,(m r).1⟩)
    exact small_biUnion t fun i _ => by
      have := (ct i).to_subtype
      exact small_countable _
  obtain ⟨M,b,closed⟩ := hull H size
  apply big.not_ge
  refine (mk_le_mk_of_subset (t:=M) (Set.iUnion_subset fun i => ?_)).trans b
  let r := F i ∩ M
  have cl : H r ⊆ M := closed _ Set.inter_subset_right ((ct i).mono Set.inter_subset_left)
  have cuts (j) (hj : j ∈ D r) : F j ⊆ M :=
    fun _ u => cl (Set.mem_biUnion hj u)
  have ins : Sun F (insert i (D r)) r := by
    refine ⟨?_,Set.pairwise_insert.mpr ⟨(m r).1.2,?_⟩⟩
    · rintro j (rfl|h)
      · exact Set.inter_subset_left
      · exact (m r).1.1 j h
    · exact fun j h _ => ⟨fun _ u => ⟨u.1,cuts _ h u.2⟩,fun _ u => ⟨u.2,cuts _ h u.1⟩⟩
  have e := (m r).eq_of_le ins (Set.subset_insert ..)
  exact cuts i (by rw [e]; exact Set.mem_insert ..)

end Delta

theorem delta {A I : Type} (big : continuum < #A)
    (F : A → Set I) (ct : ∀ i, (F i).Countable) :
    ∃ D : Set A, continuum < #D ∧ ∃ r, r.Countable ∧ Delta.Sun F D r := by
  let G (i : A) : Set (A ⊕ I) := insert (Sum.inl i) (Sum.inr '' F i)
  have c (i) : (G i).Countable := ((ct i).image Sum.inr).insert _
  let a (i : A) : (⋃ j, G j) := ⟨Sum.inl i,Set.mem_iUnion.mpr ⟨i,Set.mem_insert ..⟩⟩
  have h : Function.Injective a := fun _ _ e => Sum.inl.inj (congrArg Subtype.val e)
  obtain ⟨D,m,r,u,v⟩ := Delta.from_union G c (big.trans_le (mk_le_of_injective h))
  let S := Sum.inr ⁻¹' r
  have contain (i) (hi : i ∈ D) : S ⊆ F i := by
    intro x hx
    have w : Sum.inr x ∈ G i := u i hi hx
    simpa [G] using w
  have := large_infinite m
  let i : D := Classical.arbitrary _
  refine ⟨D,m,S,(ct _).mono (contain i i.property),contain,?_⟩
  intro j hj k hk ne x hx
  exact v hj hk ne (show Sum.inr x ∈ G j ∩ G k from
    ⟨Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx.1),
      Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx.2)⟩)

end Sacks
