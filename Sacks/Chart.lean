import Sacks.Independent

/-! Transport of readings to the countable Cantor product. A coordinate
number is assigned to each element of a countable support. The remaining
numbers are harmless, and may be constrained in a perfect product too. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Classical Cond

structure Chart (I : Type) where
  S : Set I
  ct : S.Countable
  addr : I → Nat
  inj : Set.InjOn addr S

namespace Chart

variable {I D : Type} {p q : Cond I} {i : I} {A : Nat → D → BA I}

theorem useSet (S : Set I) (ct : S.Countable) : ∃ C : Chart I, C.S = S := by
  have := ct.to_subtype
  obtain ⟨f,h⟩ := Countable.exists_injective_nat S
  refine ⟨⟨S,ct,(fun i => if hi : i ∈ S then f ⟨i,hi⟩ else 0),?_⟩,rfl⟩
  intro i hi j hj e
  simp only [dif_pos hi,dif_pos hj] at e
  exact congrArg Subtype.val (h e)

variable (C : Chart I)

def place (p : Cond I) (x : Point) : World I := fun i => (p i).param (x (C.addr i))
theorem inside (p : Cond I) (x : Point) : p.In (C.place p x) := fun _ => Tree.param_mem .. 

def restrict (p : Cond I) (T : Nat → Tree) : Cond I :=
  bounded (C.S ∪ p.supp) (C.ct.union p.ct)
    (fun i => if i ∈ C.S then (p i).map (T (C.addr i)) else p i) (by
      intro i h
      exact (if_neg (show i ∉ C.S from fun g => h (.inl g))).trans (outside (fun t => h (.inr t))))

theorem sub (p : Cond I) (T : Nat → Tree) : C.restrict p T ≤ p := by
  intro i
  change (if i ∈ C.S then (p i).map _ else _) ≤ _
  split
  · exact Tree.map_le .. 
  · exact le_rfl

theorem lift {T : Nat → Tree} {y : World I} (h : (C.restrict p T).In y) :
    ∃ x : Point, (∀ j, x j ∈ (T j).val) ∧ ∀ i ∈ C.S, C.place p x i = y i := by
  have step (j : Nat) : ∃ z ∈ (T j).val, ∀ i ∈ C.S, C.addr i = j → (p i).param z = y i := by
    by_cases e : ∃ i ∈ C.S, C.addr i = j
    · obtain ⟨i,hi,rfl⟩ := e
      have v : C.restrict p T i = (p i).map (T (C.addr i)) := if_pos hi
      have t := h i
      rw [v] at t
      obtain ⟨z,g,u⟩ := t
      refine ⟨z,g,fun k hk a => ?_⟩
      rw [C.inj hk hi a]; exact u
    · exact ⟨_,Tree.mem _,fun i hi a => (e ⟨i,hi,a⟩).elim⟩
  choose x t u using step
  exact ⟨x,t,fun i hi => u _ i hi rfl⟩

theorem nearby (p : Cond I) (x : Point) (n : Nat) :
    ∃ q ≤ p, ∀ y, q.In y → ∃ z, Near n x z ∧ ∀ i ∈ C.S, C.place p z i = y i := by
  let T (i : Nat) := Tree.full.cut (x i) (Set.mem_univ _) n
  refine ⟨_,C.sub p T,fun y h => ?_⟩
  obtain ⟨z,hz,e⟩ := C.lift h
  exact ⟨z,fun j _ => (hz j).2,e⟩

theorem controls (p : Cond I) {S : Set I} (_d : S ⊆ C.S)
    {f : World I → D} (h : Depends S f) :
    ∃ n, ∀ x y, (∀ i ∈ S, C.addr i < n → Agree n (x (C.addr i)) (y (C.addr i))) →
      f (C.place p x) = f (C.place p y) := by
  obtain ⟨K,m,g,t⟩ := h
  obtain ⟨k,hk⟩ := bounded_nat fun i : K => C.addr i
  refine ⟨max m (k+1),fun x y e => t _ _ ?_⟩
  intro i hi
  exact Tree.continuous _ ((e i (g hi)
    (lt_of_lt_of_le (Nat.lt_succ_of_le (hk ⟨i,hi⟩)) (le_max_right ..))).down (le_max_left ..))

theorem finite (p : Cond I) (r : Reading q A) (d : r.S ⊆ C.S) (n : Nat) :
    ∃ m, ∀ x y, Near m x y → r.f (C.place p x) n = r.f (C.place p y) n := by
  obtain ⟨m,g⟩ := C.controls p d (r.dep n)
  exact ⟨m,fun x y e => g x y (fun _ _ => e _)⟩

theorem prefix_control (p : Cond I) {a : Name I} (r : RealRead q a) (d : r.S ⊆ C.S)
    (n : Nat) : ∃ m, ∀ x y, (∀ i ∈ r.S, C.addr i < m →
      Agree m (x (C.addr i)) (y (C.addr i))) → Agree n (r.f (C.place p x)) (r.f (C.place p y)) := by
  choose depth h using fun j => C.controls p d (r.dep j)
  obtain ⟨m,e⟩ := prefix_bound depth n
  refine ⟨m,fun x y w j hj => h j x y ?_⟩
  intro i hi g
  exact (w i hi (lt_of_lt_of_le g (e _ hj))).down (e _ hj)

end Chart
end Sacks
