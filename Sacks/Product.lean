import Sacks.Forcing
import Sacks.Trees

/-! The countable support product of copies of perfect-tree forcing.
The points of a condition here are ordinary ground-model points. We use
them to record finite decisions made by stronger conditions. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Classical

abbrev World (I : Type) := I → Bits

@[ext] structure Cond (I : Type) where
  tree : I → Tree
  ct : {i | tree i ≠ Tree.full}.Countable

instance {I : Type} : CoeFun (Cond I) (fun _ => I → Tree) := ⟨Cond.tree⟩

namespace Cond
variable {I : Type}

instance : PartialOrder (Cond I) where
  le q p := ∀ i, q i ≤ p i
  le_refl _ _ := le_rfl
  le_trans _ _ _ a b i := (a i).trans (b i)
  le_antisymm _ _ a b := Cond.ext (funext fun i => le_antisymm (a i) (b i))

def full (I : Type) : Cond I := ⟨fun _ => Tree.full,by simp⟩
instance : Inhabited (Cond I) := ⟨full _⟩

def supp (p : Cond I) := {i | p i ≠ Tree.full}
def In (p : Cond I) (x : World I) : Prop := ∀ i, x i ∈ (p i).val
def point (p : Cond I) : World I := fun i => (p i).branch

theorem inside (p : Cond I) : p.In p.point := fun _ => Tree.mem _

variable {p q r : Cond I} {x y z : World I} {i : I}

theorem In.mono (g : q.In x) (h : q ≤ p) : p.In x := fun i => h i (g i)

theorem outside (h : i ∉ p.supp) : p i = Tree.full := not_not.mp h

theorem supp_mono (l : q ≤ p) : p.supp ⊆ q.supp := by
  intro i h u
  apply h
  exact le_antisymm (Tree.le_full _) ((l i).trans' u.ge)

def bounded (S : Set I) (c : S.Countable) (T : I → Tree)
    (a : ∀ i ∉ S, T i = Tree.full) : Cond I :=
  ⟨T,c.mono fun i h => by by_contra n; exact h (a i n)⟩

def single (p : Cond I) (i : I) (T : Tree) : Cond I :=
  bounded (insert i p.supp) (p.ct.insert i) (fun j => if j = i then T else p j) (by
    intro j h
    exact (if_neg (show j ≠ i from fun e => h (.inl e))).trans (outside (fun m => h (.inr m))))

@[simp] theorem single_at (p : Cond I) (i : I) (T : Tree) : p.single i T i = T := if_pos rfl

theorem single_other {j : I} (h : j ≠ i) (p : Cond I) (T : Tree) :
    p.single i T j = p j := if_neg h

theorem single_le {T : Tree} (h : T ≤ p i) : p.single i T ≤ p := by
  intro j
  by_cases e : j = i
  · subst j; rw [single_at]; exact h
  · rw [single_other e]

theorem through (p : Cond I) (i : I) (u : Bits) (h : u ∈ (p i).val) :
    ∃ x, p.In x ∧ x i = u := by
  refine ⟨fun j => if j = i then u else p.point j,fun j => ?_,if_pos rfl⟩
  simp only
  split
  · subst j; exact h
  · exact p.inside j

/-- A family with matching factors wherever two supports overlap
has a common extension if its index set is countable. -/
theorem combine {A : Type} [Countable A] (s : A → Cond I)
    (overlap : ∀ a b i, i ∈ (s a).supp → i ∈ (s b).supp → s a i = s b i) :
    ∃ p : Cond I, (∀ a, p ≤ s a) ∧ p.supp ⊆ ⋃ a, (s a).supp ∧
      ∀ a i, i ∈ (s a).supp → p i = s a i := by
  let U := ⋃ a, (s a).supp
  have ct : U.Countable := Set.countable_iUnion fun a => (s a).ct
  let T (i) := if h : ∃ a, i ∈ (s a).supp then s h.choose i else Tree.full
  have off : ∀ i ∉ U, T i = Tree.full := fun _ h => dif_neg (fun e => h (Set.mem_iUnion.mpr e))
  let p := bounded U ct T off
  have on (a) (i) (m : i ∈ (s a).supp) : p i = s a i := by
    have h : ∃ b, i ∈ (s b).supp := ⟨a,m⟩
    exact (dif_pos h).trans (overlap h.choose a i h.choose_spec m)
  refine ⟨p,?_,fun i hi => by by_contra g; exact hi (off _ g),on⟩
  intro a i
  by_cases h : i ∈ (s a).supp
  · exact (on a i h).le
  · rw [outside h]; exact Tree.le_full _

def Close (K : Finset I) (n : Nat) (x y : World I) : Prop :=
  ∀ i ∈ K, Agree n (x i) (y i)

variable {K L : Finset I} {m n : Nat}

theorem Close.refl (x : World I) (K : Finset I) (n : Nat) : Close K n x x :=
  fun _ _ => Agree.refl _ _
theorem Close.symm (h : Close K n x y) : Close K n y x := fun i hi => (h i hi).symm
theorem Close.trans (h : Close K n x y) (g : Close K n y z) : Close K n x z :=
  fun i hi => (h i hi).trans (g i hi)
theorem Close.down (h : Close L m x y) (k : K ⊆ L) (l : n ≤ m) : Close K n x y :=
  fun i hi => (h i (k hi)).down l

def narrow (p : Cond I) (x : World I) (h : p.In x) (K : Finset I) (n : Nat) : Cond I :=
  bounded (p.supp ∪ ↑K) (p.ct.union K.finite_toSet.countable)
    (fun i => if i ∈ K then (p i).cut (x i) (h i) n else p i) (by
      intro i hi
      exact (if_neg (show i ∉ K from fun u => hi (.inr u))).trans (outside (fun u => hi (.inl u))))

theorem narrow_le (h : p.In x) (K : Finset I) (n : Nat) :
    p.narrow x h K n ≤ p := by
  intro i
  change (if i ∈ K then _ else p i) ≤ p i
  split
  · exact fun _ g => g.1
  · exact le_rfl

theorem narrowed {h : p.In x} (t : (p.narrow x h K n).In y) : Close K n x y := by
  intro i hi
  have e : p.narrow x h K n i = (p i).cut (x i) (h i) n := if_pos hi
  have a := t i
  rw [e] at a
  exact a.2

/-- Finite rectangles are determined by finitely many bits. -/
theorem corners (K : Finset I) (n : Nat) (s : Set (World I)) :
    ∃ A : Finset (World I), (∀ x ∈ A, x ∈ s) ∧
      ∀ x ∈ s, ∃ y ∈ A, Close K n x y := by
  let f (x : World I) : K → Fin n → Bool := fun i j => x i.val j.val
  have c := Set.toFinite (f '' s)
  let R := f '' s
  have h (t : R) : ∃ x ∈ s, f x = t.val := t.property
  choose a u v using h
  letI : Fintype R := c.fintype
  refine ⟨Finset.univ.image a,?_,?_⟩
  · intro x hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hx
    exact u t
  · intro x hx
    let t : R := ⟨f x,x,hx,rfl⟩
    exact ⟨a t,Finset.mem_image_of_mem _ (Finset.mem_univ _),fun i hi j hj =>
      congrFun (congrFun (v t).symm ⟨i,hi⟩) ⟨j,hj⟩⟩

/-- A Boolean bit recording the actual generic branch at one coordinate. -/
def coord (i : I) : RealB (RO (Cond I)) := fun k =>
  ⨆ p : Cond I, ⨆ (_ : ∀ x ∈ (p i).val, x k = true), cone p

theorem coord_bit (p : Cond I) (i : I) (n : Nat) (b : Bool) :
    cone p ≤ lit (coord i n) b ↔ ∀ x ∈ (p i).val, x n = b := by
  have one (r : Cond I) (a : Bool) (g : ∀ x ∈ (r i).val, x n = a) :
      cone r ≤ lit (coord i n) a := by
    cases a
    · apply cone_not
      intro s l u
      obtain ⟨t,k,q,h⟩ := cone_pick u
      obtain ⟨v,m,c,e⟩ := cone_pick h
      obtain ⟨w,b,d⟩ := cone_below e
      have no := (g _ ((d.trans (m.trans (k.trans l))) i (w.inside i))).symm.trans
        (c _ (b i (w.inside i)))
      contradiction
    · exact le_iSup_of_le r (le_iSup_of_le g le_rfl)
  refine ⟨fun h x hx => ?_,one p b⟩
  let T := (p i).cut x hx (n+1)
  let q := p.single i T
  have l : q ≤ p := single_le (fun _ y => y.1)
  have u : ∀ y ∈ (q i).val, y n = x n := by
    unfold q
    rw [single_at]
    exact fun _ t => (t.2 n (Nat.lt_succ_self n)).symm
  exact unique_bit (cone_ne q) (one _ _ u) ((cone_mono l).trans h)

theorem coord_sep (i j : I) (h : i ≠ j) :
    ⊤ ≤ (coord i ≈ᵣ coord j)ᶜ := by
  apply notB_intro
  intro a _ n g
  obtain ⟨p,l⟩ := ro_dense n
  obtain ⟨x,hx,ne⟩ : ∃ x ∈ (p i).val, x ≠ (p j).branch := by
    by_cases u : (p i).branch = (p j).branch
    · obtain ⟨x,t,_,e⟩ := (p i).property.split _ (p i).mem 0
      exact ⟨x,t,by rw [← u]; exact Ne.symm e⟩
    · exact ⟨_,Tree.mem _,u⟩
  obtain ⟨k,d⟩ := bits_apart ne
  let q := p.single i ((p i).cut x hx (k+1))
  have b : q ≤ p := single_le (fun _ y => y.1)
  have a' : cone q ≤ lit (coord i k) (x k) := by
    apply (coord_bit ..).mpr
    unfold q
    rw [single_at]
    exact fun _ u => (u.2 k (Nat.lt_succ_self k)).symm
  have z := (coord_bit ..).mp ((bit_same ((cone_mono b).trans (l.trans g)) k _).mp a')
  unfold q at z
  rw [single_other h.symm] at z
  exact d (z _ (p j).mem).symm

end Cond
end Sacks
