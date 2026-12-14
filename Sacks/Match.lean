import Sacks.Recover

/-!
First thinning. Record a bottom reading in countably many coordinates.
Its values on finite square patterns determine it even off the condition.
The common root is numbered consistently, so two such readings agree
when corresponding private inputs are identified.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Matching
open Cardinal Classical Cond

abbrev I := Idx
abbrev B := BA I
abbrev P := Cond I
abbrev W := World I
abbrev Xs := I → Name I

abbrev Sample := Σ n : Nat, Fin n → Fin n → Bool
abbrev Code := Sample → Bits

def testPoint (t : Sample) : Point := fun i j =>
  if h : i < t.1 then if k : j < t.1 then t.2 ⟨i,h⟩ ⟨j,k⟩ else false else false

theorem sample (x : Point) (n : Nat) : ∃ a, Near n x (testPoint a) := by
  refine ⟨⟨n,fun i j => x i j⟩,fun i hi j hj => ?_⟩
  simp [testPoint, hi, hj]

theorem smallCode : #Code ≤ continuum := small_fun le_rfl

structure Leaf (X : Xs) where
  id : I
  p : P
  r : RealRead p (X id)
  C : Chart I
  eq : C.S = r.S

variable {X : Xs} {p : P}

namespace Leaf
variable (a : Leaf X)
abbrev S := a.r.S
abbrev addr := a.C.addr
def eval (x : Point) : Bits := a.r.f (fun j => x (a.addr j))
def code : Code := fun u => a.eval (testPoint u)
def root (R : Set I) (j : R) := (a.p j.val,a.addr j.val)

theorem inj : Set.InjOn a.addr a.S := by
  rw [show a.S = a.C.S from a.eq.symm]
  exact a.C.inj

theorem finite (n : Nat) : ∃ k, ∀ x y, Near k x y → a.eval x n = a.eval y n := by
  obtain ⟨K,m,_,h⟩ := a.r.dep n
  obtain ⟨u,hu⟩ := bounded_nat fun i : K => a.addr i
  refine ⟨max m (u+1),fun x y e => h _ _ ?_⟩
  intro i hi
  exact (e _ (lt_of_lt_of_le (Nat.lt_succ_of_le (hu ⟨i,hi⟩)) (le_max_right ..))).down
    (le_max_left ..)

theorem eval_eq {a b : Leaf X} (h : a.code = b.code) (x : Point) :
    a.eval x = b.eval x := by
  funext n
  obtain ⟨m,hm⟩ := a.finite n
  obtain ⟨k,hk⟩ := b.finite n
  obtain ⟨t,u⟩ := sample x (max m k)
  have v : a.eval (testPoint t) = b.eval (testPoint t) := congrFun h t
  rw [hm x _ (fun i hi => (u i (lt_of_lt_of_le hi (le_max_left ..))).down (le_max_left ..)),
      hk x _ (fun i hi => (u i (lt_of_lt_of_le hi (le_max_right ..))).down (le_max_right ..)),v]

/-- Fill all used positions simultaneously. Unused positions do not matter. -/
theorem matched {a b : Leaf X} (h : a.code = b.code) (x y : W)
    (e : ∀ i ∈ a.S, ∀ j ∈ b.S, a.addr i = b.addr j → x i = y j) :
    a.r.f x = b.r.f y := by
  have fill (k : Nat) : ∃ z : Bits, (∀ i ∈ a.S, a.addr i = k → x i = z) ∧
      (∀ j ∈ b.S, b.addr j = k → y j = z) := by
    by_cases u : ∃ i ∈ a.S, a.addr i = k
    · obtain ⟨i,hi,rfl⟩ := u
      exact ⟨x i,fun j hj g => congrArg x (a.inj hj hi g),fun j hj g => (e i hi j hj g.symm).symm⟩
    by_cases v : ∃ j ∈ b.S, b.addr j = k
    · obtain ⟨j,hj,rfl⟩ := v
      exact ⟨y j,fun i hi g => (u ⟨i,hi,g⟩).elim,fun i hi g => congrArg y (b.inj hi hj g)⟩
    exact ⟨fun _ => false,fun i hi g => (u ⟨i,hi,g⟩).elim,fun j hj g => (v ⟨j,hj,g⟩).elim⟩
  choose z hz gz using fill
  calc
    a.r.f x = a.eval z := a.r.eq_of (fun i hi => hz _ i hi rfl)
    _ = b.eval z := eval_eq h z
    _ = b.r.f y := b.r.eq_of (fun j hj => (gz _ j hj rfl).symm)

/-- Extend the private tree list to all positions for the second thinning. -/
def shape (R : Set I) (q : P) (k : Nat) : Tree :=
  if h : ∃ i ∈ a.S \ R, a.addr i = k then q h.choose else Tree.full

theorem shape_at {R : Set I} {i : I} (q : P) (hi : i ∈ a.S \ R) :
    a.shape R q (a.addr i) = q i := by
  have h : ∃ j ∈ a.S \ R, a.addr j = a.addr i := ⟨i,hi,rfl⟩
  rw [shape,dif_pos h,a.inj h.choose_spec.1.1 hi.1 h.choose_spec.2]

end Leaf

structure Family (p : P) (X : Xs) (A : Type) where
  R : Set I
  a : A → Leaf X
  below : ∀ j, (a j).p ≤ p
  idx : Function.Injective (fun j => (a j).id)
  root : ∀ j, R ⊆ (a j).S
  sep : ∀ j k, j ≠ k → (a j).S ∩ (a k).S ⊆ R
  onRoot : ∀ j k, ∀ i ∈ R, (a j).p i = (a k).p i ∧ (a j).addr i = (a k).addr i
  same : ∀ j k, (a j).code = (a k).code

theorem first (p : P) (X : Xs) :
    ∃ A : Type, continuum < #A ∧ Nonempty (Family p X A) := by
  have make (j : Labels) : ∃ a : Leaf X, a.id = (0,some j) ∧ a.p ≤ p := by
    obtain ⟨q,l,⟨r⟩⟩ := real_read p (X (0,some j))
    obtain ⟨C,u⟩ := Chart.useSet r.S r.ct
    exact ⟨⟨_,q,r,C,u⟩,rfl,l⟩
  choose a idx below using make
  obtain ⟨D,big,R,ct,h,k⟩ := delta many_labels (fun j => (a j).S) (fun j => (a j).r.ct)
  have := ct.to_subtype
  obtain ⟨U,m,e⟩ := thin big (fun j : D => ((a j).root R,(a j).code))
    (small_prod (small_fun (small_prod Tree.small (small_countable _))) smallCode)
  have sub (i j : U) (g : i.val.val = j.val.val) : i = j := Subtype.ext (Subtype.ext g)
  refine ⟨U,m,⟨R,(fun j => a j.val.val),fun _ => below _,?_,fun j => h _ j.val.property,
    fun j t ne => k j.val.property t.val.property (fun g => ne (sub _ _ g)),?_,
    fun j t => (Prod.mk.inj (e _ j.property _ t.property)).2⟩⟩
  · intro j t g
    dsimp only at g
    rw [idx,idx] at g
    exact sub j t (Option.some.inj (Prod.mk.inj g).2)
  · intro j t i hi
    exact Prod.mk.inj (congrFun (Prod.mk.inj (e _ j.property _ t.property)).1 ⟨i,hi⟩)

end Sacks.Matching
