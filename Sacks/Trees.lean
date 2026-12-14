import Sacks.Delta
import Sacks.Programs

/-! Perfect factors of the product. Splitting at the first variable
bit gives a canonical parametrization of every factor. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Classical

theorem bits_apart {x y : Bits} (h : x ≠ y) : ∃ i, x i ≠ y i := by
  by_contra! a
  exact h (funext a)

theorem full_perfect : Perfect (fun _ => True) := by
  refine ⟨⟨fun _ => false,trivial⟩,by simp,?_⟩
  intro x _ n
  refine ⟨fun i => if i = n then !(x i) else x i,trivial,
    fun i hi => (if_neg (Nat.ne_of_lt hi)).symm,?_⟩
  intro h
  have t := congrFun h n
  simp at t

theorem Perfect.restrict {S T : Bits → Prop} (p : Perfect S)
    (h : ∃ x, S x ∧ T x) (n : Nat) (g : ∀ x y, T x → Agree n x y → T y) :
    Perfect (fun x => S x ∧ T x) := by
  refine ⟨h,?_,?_⟩
  · intro x hx
    by_cases a : S x
    · exact ⟨n,fun y e hy => hx ⟨a,g y x hy.2 e.symm⟩⟩
    · obtain ⟨m,l⟩ := p.closed x a
      exact ⟨m,fun y e hy => l y e hy.1⟩
  · rintro x ⟨u,v⟩ k
    obtain ⟨y,t,e,d⟩ := p.split x u (max k n)
    exact ⟨y,⟨t,g x y v (e.down (le_max_right ..))⟩,e.down (le_max_left ..),d⟩

abbrev Tree := {s : Set Bits // Perfect s}

namespace Tree

def full : Tree := ⟨Set.univ,full_perfect⟩
instance : Inhabited Tree := ⟨full⟩

theorem le_full (T : Tree) : T ≤ full := Set.subset_univ _

def branch (T : Tree) : Bits := T.property.nonempty.choose
theorem mem (T : Tree) : T.branch ∈ T.val := T.property.nonempty.choose_spec

def cut (T : Tree) (x : Bits) (h : x ∈ T.val) (n : Nat) : Tree :=
  ⟨{y | y ∈ T.val ∧ Agree n x y}, T.property.restrict (T:=Agree n x)
    ⟨x,h,Agree.refl _ _⟩ n (fun _ _ a b => a.trans b)⟩

def union (S T : Tree) : Tree :=
  ⟨S.val ∪ T.val,by
    refine ⟨⟨_,Or.inl S.mem⟩,?_,?_⟩
    · intro x h
      obtain ⟨n,a⟩ := S.property.closed x (fun t => h (Or.inl t))
      obtain ⟨m,b⟩ := T.property.closed x (fun t => h (Or.inr t))
      exact ⟨max n m,fun y l u =>
        u.elim (a _ (l.down (le_max_left ..))) (b _ (l.down (le_max_right ..)))⟩
    · rintro x (h|h) n
      · obtain ⟨y,t,l,u⟩ := S.property.split x h n
        exact ⟨y,.inl t,l,u⟩
      · obtain ⟨y,t,l,u⟩ := T.property.split x h n
        exact ⟨y,.inr t,l,u⟩⟩

def prefixes (T : Tree) : Set Word := {w | ∃ x ∈ T.val, ∃ n, start x n = w}

theorem determined {S T : Tree} (h : S.prefixes ⊆ T.prefixes) : S ≤ T := by
  intro x hx
  by_contra no
  obtain ⟨m,g⟩ := T.property.closed _ no
  obtain ⟨y,hy,n,e⟩ := h (show start x m ∈ S.prefixes from ⟨x,hx,m,rfl⟩)
  have l : n = m := by simpa using congrArg List.length e
  subst n
  refine g y (fun i hi => ?_) hy
  rw [← start_at x m i hi,← e,start_at _ _ _ hi]

open Cardinal in
theorem small : #Tree ≤ continuum := by
  have inj : Function.Injective prefixes := fun _ _ e =>
    le_antisymm (determined e.subset) (determined e.symm.subset)
  apply (mk_le_of_injective inj).trans
  rw [mk_set,cont_eq]
  exact power_le_power_left two_ne_zero mk_le_aleph0

def varies (T : Tree) (i : Nat) : Prop := ∀ b, ∃ x ∈ T.val, x i = b

theorem variable_bit (T : Tree) : ∃ i, T.varies i := by
  obtain ⟨y,h,_,d⟩ := T.property.split _ T.mem 0
  obtain ⟨i,e⟩ := bits_apart d
  refine ⟨i,fun b => ?_⟩
  by_cases l : T.branch i = b
  · exact ⟨_,T.mem,l⟩
  · exact ⟨_,h,by revert e l; cases T.branch i <;> cases y i <;> cases b <;> decide⟩

def fork (T : Tree) := Nat.find T.variable_bit
theorem at_fork (T : Tree) : T.varies T.fork := Nat.find_spec T.variable_bit

def child (T : Tree) (b : Bool) : Tree :=
  ⟨{x | x ∈ T.val ∧ x T.fork = b}, T.property.restrict (T:=fun x => x T.fork = b)
    (T.at_fork b) (T.fork+1) (fun _ _ e l => (l _ (Nat.lt_succ_self _)).symm.trans e)⟩

theorem child_le (T : Tree) (b : Bool) : T.child b ≤ T := fun _ h => h.1

theorem child_deeper (T : Tree) (b : Bool) : T.fork < (T.child b).fork := by
  have le : T.fork ≤ (T.child b).fork := Nat.find_min' T.variable_bit
    (show T.varies (T.child b).fork from fun v => by
      obtain ⟨x,h,t⟩ := (T.child b).at_fork v
      exact ⟨x,h.1,t⟩)
  apply lt_of_le_of_ne le
  intro e
  obtain ⟨x,h,t⟩ := (T.child b).at_fork (!b)
  rw [← e,h.2] at t
  simp at t

theorem initial (T : Tree) {x y : Bits} (hx : x ∈ T.val) (hy : y ∈ T.val) :
    Agree T.fork x y := by
  intro i hi
  by_contra ne
  apply Nat.find_min T.variable_bit hi
  intro b
  by_cases e : x i = b
  · exact ⟨x,hx,e⟩
  · exact ⟨y,hy,by revert ne e; cases x i <;> cases y i <;> cases b <;> decide⟩

def follow (T : Tree) (z : Bits) : Nat → Tree
  | 0 => T
  | n+1 => (follow T z n).child (z n)

theorem nested (T : Tree) (z : Bits) : Antitone (follow T z) :=
  antitone_nat_of_succ_le fun _ => child_le .. 

theorem length (T : Tree) (z : Bits) (n : Nat) : n ≤ (T.follow z n).fork := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact lt_of_le_of_lt ih (child_deeper _ _)

theorem follow_same (T : Tree) {x y : Bits} {n : Nat} (h : Agree n x y) :
    T.follow x n = T.follow y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [follow,follow,ih (h.down (Nat.le_succ n)),h n (Nat.lt_succ_self n)]

/-- The canonical parametrization by the successive choices of children. -/
def param (T : Tree) (x : Bits) : Bits := fun n => (T.follow x (n+1)).branch n

theorem through (T : Tree) (x : Bits) (n : Nat) : T.param x ∈ (T.follow x n).val := by
  by_contra no
  obtain ⟨m,g⟩ := (T.follow x n).property.closed _ no
  let y := (T.follow x (max m n)).branch
  have my : y ∈ (T.follow x (max m n)).val := mem _
  refine g y (fun i hi => ?_) (T.nested x (le_max_right ..) my)
  have h : i+1 ≤ max m n := le_trans hi (le_max_left ..)
  exact (initial _ (mem _) (T.nested x h my)) i
    (lt_of_lt_of_le (Nat.lt_succ_self _) (T.length x _))

theorem param_mem (T : Tree) (x : Bits) : T.param x ∈ T.val := T.through x 0

theorem continuous (T : Tree) {x y : Bits} {n} (h : Agree n x y) :
    Agree n (T.param x) (T.param y) := by
  have a := T.through x n
  rw [T.follow_same h] at a
  exact (initial _ a (T.through y n)).down (T.length y n)

theorem inverse (T : Tree) (x : Bits) (n : Nat) :
    ∃ k, ∀ y, Agree k (T.param x) (T.param y) → Agree n x y := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    obtain ⟨k,g⟩ := ih
    refine ⟨max k ((T.follow x n).fork+1),fun y l => ?_⟩
    have w := g y (l.down (le_max_left ..))
    have b : T.param y ∈ ((T.follow x n).child (y n)).val := by
      rw [T.follow_same w]; exact T.through y (n+1)
    have a : T.param x ∈ ((T.follow x n).child (x n)).val := T.through x (n+1)
    intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|t
    · exact a.2.symm.trans ((l _ (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..))).trans b.2)
    · exact w _ t

theorem inj (T : Tree) : Function.Injective T.param := by
  intro x y h
  funext i
  obtain ⟨k,g⟩ := T.inverse x (i+1)
  exact g y (by rw [h]; exact Agree.refl _ _) i (Nat.lt_succ_self i)

theorem onto (T : Tree) {x : Bits} (h : x ∈ T.val) : ∃ y, T.param y = x := by
  let P := {U : Tree // x ∈ U.val}
  let next (u : P) : P := ⟨u.val.child (x u.val.fork),u.property,rfl⟩
  let s : Nat → P := Nat.rec (motive:=fun _ => P) ⟨T,h⟩ fun _ u => next u
  let y : Bits := fun i => x (s i).val.fork
  have eq (n) : T.follow y n = (s n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [follow,ih]
  refine ⟨y,?_⟩
  funext i
  have hi : x ∈ (T.follow y (i+1)).val := by rw [eq]; exact (s (i+1)).property
  exact (initial _ (T.through y (i+1)) hi) i
    (lt_of_lt_of_le (Nat.lt_succ_self _) (T.length _ _))

def map (T S : Tree) : Tree :=
  ⟨T.param '' S.val,by
    refine ⟨⟨_,_,S.mem,rfl⟩,?_,?_⟩
    · intro x h
      by_cases u : x ∈ T.val
      · obtain ⟨a,rfl⟩ := T.onto u
        obtain ⟨n,g⟩ := S.property.closed a (fun t => h ⟨_,t,rfl⟩)
        obtain ⟨k,e⟩ := T.inverse a n
        refine ⟨k,?_⟩
        rintro _ l ⟨b,hb,rfl⟩
        exact g b (e b l) hb
      · obtain ⟨n,w⟩ := T.property.closed _ u
        refine ⟨n,?_⟩
        rintro _ l ⟨y,_,rfl⟩
        exact w _ l (T.param_mem _)
    · rintro _ ⟨a,h,rfl⟩ n
      obtain ⟨b,u,g,d⟩ := S.property.split a h n
      exact ⟨_,⟨_,u,rfl⟩,T.continuous g,fun e => d (T.inj e)⟩⟩

theorem map_le (T S : Tree) : T.map S ≤ T := by
  rintro _ ⟨y,_,rfl⟩
  exact T.param_mem y

end Tree
end Sacks
