import Sacks.Product

/-! Extending one finite cell without losing any of the other cells. -/

set_option autoImplicit false
noncomputable section
namespace Sacks

open Classical

theorem bounded_nat {A : Type} [Finite A] (f : A → Nat) : ∃ m, ∀ a, f a ≤ m := by
  obtain ⟨m,h⟩ := (Set.finite_range f).exists_le
  exact ⟨m,fun x => h _ (Set.mem_range_self _)⟩

namespace Tree

def splice (T U : Tree) (x : Bits) (n : Nat) : Tree :=
  ⟨{y | y ∈ U.val ∨ (y ∈ T.val ∧ ¬Agree n x y)},by
    refine ⟨⟨_,Or.inl U.mem⟩,?_,?_⟩
    · intro y h
      obtain ⟨m,g⟩ := U.property.closed y (fun t => h (Or.inl t))
      by_cases t : y ∈ T.val
      · have a : Agree n x y := by_contra fun f => h (Or.inr ⟨t,f⟩)
        exact ⟨max m n,fun z l w => w.elim (g _ (l.down (le_max_left ..)))
          (fun f => f.2 (a.trans (l.down (le_max_right ..))))⟩
      · obtain ⟨k,f⟩ := T.property.closed _ t
        exact ⟨max m k,fun z l w => w.elim (g _ (l.down (le_max_left ..)))
          (fun u => f _ (l.down (le_max_right ..)) u.1)⟩
    · rintro y (h|⟨h,d⟩) m
      · obtain ⟨z,g,a,e⟩ := U.property.split _ h m
        exact ⟨z,Or.inl g,a,e⟩
      · obtain ⟨z,g,a,e⟩ := T.property.split _ h (max m n)
        exact ⟨z,Or.inr ⟨g,fun u => d (u.trans (a.down (le_max_right ..)).symm)⟩,
          a.down (le_max_left ..),e⟩⟩

theorem split_height (T : Tree) (n : Nat) :
    ∃ m, ∀ x ∈ T.val, ∃ y ∈ T.val, Agree n x y ∧ ¬Agree m x y := by
  let f (x : Bits) : Fin n → Bool := fun i => x i
  let A := f '' T.val
  have c (t : A) : ∃ x ∈ T.val, f x = t.val := t.property
  choose a mem eq using c
  choose b inside agree ne using fun t => T.property.split _ (mem t) n
  choose index d using fun t => bits_apart (ne t)
  obtain ⟨m,h⟩ := bounded_nat index
  refine ⟨m+1,fun x hx => ?_⟩
  let t : A := ⟨f x,x,hx,rfl⟩
  have w : Agree n x (a t) := fun i hi => congrFun (eq t).symm ⟨i,hi⟩
  by_cases e : Agree (m+1) x (a t)
  · exact ⟨b t,inside _,w.trans (agree t),fun u =>
      d t ((e.symm.trans u) (index t) (Nat.lt_succ_of_le (h t)))⟩
  · exact ⟨_,mem t,w,e⟩

end Tree

namespace Cond
variable {I D : Type} {p q r : Cond I} {K : Finset I} {n : Nat} {x y : World I}

def Protect (K : Finset I) (n : Nat) (p q : Cond I) : Prop :=
  q ≤ p ∧ ∀ i ∈ K, ∀ x ∈ (p i).val, ∃ y ∈ (q i).val, Agree n x y

theorem Protect.refl (p : Cond I) (K : Finset I) (n : Nat) : Protect K n p p :=
  ⟨le_rfl,fun _ _ x h => ⟨x,h,Agree.refl _ _⟩⟩

theorem Protect.trans (h : Protect K n p q) (g : Protect K n q r) : Protect K n p r := by
  refine ⟨g.1.trans h.1,fun i hi x hx => ?_⟩
  obtain ⟨y,t,e⟩ := h.2 i hi x hx
  obtain ⟨z,u,f⟩ := g.2 i hi y t
  exact ⟨z,u,e.trans f⟩

theorem Protect.cover (h : Protect K n p q) (a : p.In x) : ∃ y, q.In y ∧ Close K n x y := by
  have ex (i : I) : ∃ v ∈ (q i).val, i ∈ K → Agree n (x i) v := by
    by_cases t : i ∈ K
    · obtain ⟨y,b,e⟩ := h.2 i t _ (a i)
      exact ⟨y,b,fun _ => e⟩
    · exact ⟨_,(q i).mem,fun e => (t e).elim⟩
  choose y f g using ex
  exact ⟨y,f,g⟩

theorem splice {hx : p.In x} (l : q ≤ p.narrow x hx K n) :
    ∃ r, Protect K n p r ∧ ∀ y (hy : r.In y), Close K n x y → r.narrow y hy K n ≤ q := by
  let T (i) := if i ∈ K then (p i).splice (q i) (x i) n else q i
  let r := bounded (q.supp ∪ ↑K) (q.ct.union K.finite_toSet.countable) T (by
    intro i h
    exact (if_neg (show i ∉ K from fun g => h (.inr g))).trans (outside (fun u => h (.inl u))))
  have a : q ≤ p := l.trans (narrow_le hx K n)
  have onK (i) (hi : i ∈ K) : r i = (p i).splice (q i) (x i) n := if_pos hi
  have offK (i) (hi : i ∉ K) : r i = q i := if_neg hi
  refine ⟨r,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases t : i ∈ K
    · rw [onK i t]; exact fun _ g => g.elim (fun v => a i v) And.left
    · rw [offK i t]; exact a i
  · intro i hi z hz
    rw [onK i hi]
    by_cases b : Agree n (x i) z
    · have e : p.narrow x hx K n i = (p i).cut _ (hx i) n := if_pos hi
      have m := l i (q i).mem
      rw [e] at m
      exact ⟨_,.inl (q i).mem,b.symm.trans m.2⟩
    · exact ⟨_,.inr ⟨hz,b⟩,Agree.refl _ _⟩
  · intro y hy c i
    by_cases hi : i ∈ K
    · have e : r.narrow y hy K n i = (r i).cut _ (hy i) n := if_pos hi
      intro z hz
      rw [e] at hz
      have u := hz.1
      rw [onK i hi] at u
      exact u.resolve_right (fun h => h.2 ((c i hi).trans hz.2))
    · exact (narrow_le hy K n i).trans (offK i hi).le

theorem narrow_mono (l : q ≤ p) {hx : q.In x} {hy : p.In y} (e : Close K n y x) :
    q.narrow x hx K n ≤ p.narrow y hy K n := by
  intro i
  by_cases hi : i ∈ K
  · have c : q.narrow x hx K n i = (q i).cut _ (hx i) n := if_pos hi
    have d : p.narrow y hy K n i = (p i).cut _ (hy i) n := if_pos hi
    rw [c,d]
    exact fun _ u => ⟨l i u.1,(e i hi).trans u.2⟩
  · have d : p.narrow y hy K n i = p i := if_neg hi
    rw [d]
    exact (narrow_le hx K n i).trans (l i)

def Picks (K : Finset I) (n : Nat) (a : D → RO (Cond I))
    (p : Cond I) (x : World I) (v : D) : Prop :=
  ∀ y (h : p.In y), Close K n x y → cone (p.narrow y h K n) ≤ a v

theorem cells (a : D → RO (Cond I)) (g : cone p ≤ ⨆ v, a v) (K : Finset I) (n : Nat)
    (A : Finset (World I)) (ha : ∀ x ∈ A, p.In x) :
    ∃ q, Protect K n p q ∧ ∀ x ∈ A, ∃ v, Picks K n a q x v := by
  induction A using Finset.induction_on with
  | empty => exact ⟨_,Protect.refl _ _ _,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨q,h,u⟩ := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    obtain ⟨y,hy,e⟩ := h.cover (ha x (Finset.mem_insert_self ..))
    obtain ⟨s,l,v,t⟩ := cone_pick
      ((cone_mono ((narrow_le hy K n).trans h.1)).trans g)
    obtain ⟨r,j,w⟩ := splice l
    refine ⟨r,h.trans j,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|m
    · exact ⟨v,fun b hb d => (cone_mono (w b hb (e.symm.trans d))).trans t⟩
    · obtain ⟨b,hb⟩ := u z m
      exact ⟨b,fun i hi d => (cone_mono (narrow_mono j.1 (Close.refl i K n))).trans
        (hb i (hi.mono j.1) d)⟩

theorem decide_all [Nonempty D] (a : D → RO (Cond I)) (g : cone p ≤ ⨆ v, a v)
    (K : Finset I) (n : Nat) :
    ∃ q, Protect K n p q ∧ ∃ f : World I → D,
      (∀ x y, Close K n x y → f x = f y) ∧
      ∀ x (h : q.In x), cone (q.narrow x h K n) ≤ a (f x) := by
  obtain ⟨A,hA,c⟩ := corners K n {x | p.In x}
  obtain ⟨q,h,g⟩ := cells a g K n A hA
  let f (x) := Classical.epsilon (Picks K n a q x)
  refine ⟨q,h,f,?_,?_⟩
  · intro x y e
    apply congrArg Classical.epsilon
    funext v; apply propext
    exact ⟨fun u z hz d => u z hz (e.trans d),fun u z hz d => u z hz (e.symm.trans d)⟩
  · intro x hx
    obtain ⟨y,hy,e⟩ := c x (hx.mono h.1)
    obtain ⟨v,m⟩ := g y hy
    have u : Picks K n a q x (f x) := Classical.epsilon_spec
      (p:=Picks K n a q x) ⟨v,fun z hz d => m z hz (e.symm.trans d)⟩
    exact u x hx (Close.refl _ _ _)

end Cond
end Sacks
