import Sacks.Primitive
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.List

/-! Finite column diagrams for countable extensions. The right-hand
bit always has a strictly smaller index. Thus even simultaneous equations
between reals have a solution obtained by tracing the individual bits. -/

set_option autoImplicit false
noncomputable section
namespace Sacks.Diagram
open Classical

def col (i k : Nat) := Nat.pair (i+1) k + 1
def free (k : Nat) := Nat.pair 0 k + 1

theorem lt_col (i k : Nat) : k < col i k := Nat.lt_succ_of_le (Nat.right_le_pair ..)
theorem le_col (i k : Nat) : i ≤ col i k :=
  Nat.le_succ_of_le (Nat.le_trans (Nat.le_succ _) (Nat.left_le_pair ..))

theorem copy_TR {x y : Bits} {g : Nat → Nat} (hg : Primrec g)
    (h : ∀ k, y (g k) = x k) : TR x y := by
  let P (t : Ticket) := decide ((t.2.2.1)[g t.1]? = some t.2.1)
  have hp : Primrec P := Primrec.eq.decide.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (hg.comp Primrec.fst)) (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
  obtain ⟨e,he⟩ := compile hp
  refine ⟨e,fun k b => ?_⟩
  constructor
  · rintro ⟨l,t,ht⟩
    obtain ⟨j,hj⟩ := (he k b (start y l)).mp ⟨t,ht⟩
    simp only [P,decide_eq_true_eq] at hj
    rw [← h k,← start_at y l (g k) (by
      by_contra! a
      rw [List.getElem?_eq_none (by simpa using a)] at hj
      contradiction)]
    simp [fill,List.getD_eq_getElem?_getD,hj]
  · intro hb
    refine ⟨g k + 1,(he k b _).mpr ⟨0,?_⟩⟩
    simp [P,start,h,hb]

theorem col_TR {x y : Bits} {i : Nat} (h : ∀ k, y (col i k) = x k) : TR x y :=
  copy_TR (Primrec.nat_add.comp (pairPR.comp (Primrec.const (i+1)) Primrec.id)
    (Primrec.const 1)) h

abbrev Wires (α : Type) := Finset (α × Nat × α)
abbrev Values := Bits → Bits
abbrev Order := Bits → Bits → Prop

def Fits {α : Type} (D : Wires α) (Y : α → Bits) : Prop :=
  ∀ x i y, (x,i,y) ∈ D → ∀ k, Y x (col i k) = Y y k

def Functional (D : Wires Bits) : Prop :=
  ∀ x i y z, (x,i,y) ∈ D → (x,i,z) ∈ D → y = z

def Link (D : Wires Bits) (x : Bits) (n : Nat) (v : Bits × Nat) : Prop :=
  ∃ i, (x,i,v.1) ∈ D ∧ n = col i v.2

def solve (D : Wires Bits) (Y : Values) (x : Bits) (n : Nat) : Bool :=
  if h : ∃ v, Link D x n v then
    solve D Y h.choose.1 h.choose.2
  else Y x n
termination_by n
decreasing_by
  obtain ⟨i,_,e⟩ := h.choose_spec
  exact lt_of_lt_of_eq (lt_col i h.choose.2) e.symm

variable {D : Wires Bits} {Y W : Values} {x : Bits}

theorem linked_unique (f : Functional D) {n : Nat} {v w}
    (h : Link D x n v) (g : Link D x n w) : v = w := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,hj,ej⟩ := g
  obtain ⟨e,k⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj (ei.symm.trans ej))
  cases Nat.succ.inj e
  exact Prod.ext (f x i _ _ hi hj) k

theorem solves (f : Functional D) (Y : Values) : Fits D (solve D Y) := by
  intro x i y h k
  have u : Link D x (col i k) (y,k) := ⟨i,h,rfl⟩
  have g : ∃ v, Link D x (col i k) v := ⟨_,u⟩
  rw [solve,dif_pos g,linked_unique f g.choose_spec u]

theorem solve_free (D : Wires Bits) (Y : Values) (x : Bits) (k : Nat) :
    solve D Y x (free k) = Y x (free k) := by
  rw [solve,dif_neg]
  rintro ⟨v,i,_,e⟩
  exact Nat.zero_ne_add_one _ (Nat.pair_eq_pair.mp (Nat.succ.inj e)).1

theorem solve_unwired (h : ∀ i y, (x,i,y) ∉ D) (Y : Values) : solve D Y x = Y x := by
  funext n
  rw [solve,dif_neg]
  rintro ⟨v,i,l,_⟩
  exact h _ _ l

/-- Trace through any set of positions closed under the equations. -/
theorem unchanged (U : Bits → Nat → Prop)
    (base : ∀ x n, U x n → W x n = Y x n)
    (step : ∀ x i y, (x,i,y) ∈ D → ∀ k, U x (col i k) →
      U y k ∧ Y x (col i k) = Y y k) (x n) (u : U x n) :
    solve D W x n = Y x n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    rw [solve]
    split
    · rename_i h
      obtain ⟨i,hi,e⟩ := h.choose_spec
      have l := lt_of_lt_of_eq (lt_col i h.choose.2) e.symm
      have v := step x i _ hi _ (e ▸ u)
      exact (ih _ l _ v.1).trans (v.2.symm.trans (congrArg (Y x) e.symm))
    · exact base _ _ u

def front {α : Type} (L : List α) (Y : α → Bits) (n : Nat) : List Word :=
  L.map fun x => start (Y x) n

theorem front_iff {α : Type} {L : List α} {Y W : α → Bits} {n : Nat} :
    front L Y n = front L W n ↔ ∀ x ∈ L, Agree n (Y x) (W x) := by
  unfold front
  rw [List.map_inj_left]
  refine ⟨fun h x hx i hi => ?_,fun h x hx => start_eq (h x hx)⟩
  rw [← start_at (Y x) n i hi,h x hx,start_at _ n i hi]

/-! We use a countable family of open tests. Its basic members detect a
wrong output on a finite oracle transcript. The only closure operation
needed is projection through a finite diagram, including a finite lock on
the diagram's solution. -/

abbrev Test := Set (List Word)

def Hit {α : Type} (T : Test) (L : List α) (Y : α → Bits) : Prop :=
  ∃ n, front L Y n ∈ T

def bad (e : Nat) : Test :=
  {w | ∃ a b : Word, w = [a,b] ∧ ∃ n v m k, n < a.length ∧ m ≤ b.length ∧
       raw e n v (start (fill b) m) k = true ∧ fill a n ≠ v}

theorem bad_iff {e : Nat} {x y : Bits} :
    Hit (bad e) [x,y] Y ↔ ∃ n v m k, raw e n v (start (Y y) m) k = true ∧ Y x n ≠ v := by
  constructor
  · rintro ⟨t,a,b,u,n,v,m,k,na,mb,h,g⟩
    simp [front] at u
    obtain ⟨rfl,rfl⟩ := u
    simp only [start_length] at na mb
    rw [start_le mb] at h
    rw [start_at _ _ _ na] at g
    exact ⟨n,v,m,k,h,g⟩
  · rintro ⟨n,v,m,k,h,g⟩
    let t := n+m+1
    have l : n < t := by unfold t; omega
    have r : m ≤ t := by unfold t; omega
    exact ⟨t, start (Y x) t,start (Y y) t,rfl,n,v,m,k,by simpa using l,
      by simpa using r,by rwa [start_le r],by rwa [start_at _ _ _ l]⟩

abbrev Data := List Nat × List Nat × Wires Nat × List Nat × Nat × List Word

def project (T : Test) (c : Data) : Test :=
  let (o,l,d,r,k,f) := c
  {w | ∃ (m : Nat) (Z : Nat → Bits), k ≤ m ∧ front o Z m = w ∧
    Fits d Z ∧ front r Z k = f ∧ ∃ j ≤ m, front l Z j ∈ T}

def levels : Nat → Set Test
  | 0 => Set.range bad
  | n+1 => Set.range (fun p : (levels n) × Data => project p.1.val p.2)

def tests : Set Test := ⋃ n, levels n

theorem tests_countable : tests.Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.countable_range _
  | succ n ih =>
    have := ih.to_subtype
    exact Set.countable_range _

theorem bad_test (e : Nat) : bad e ∈ tests :=
  Set.mem_iUnion.mpr ⟨0,e,rfl⟩

theorem project_test {T : Test} (h : T ∈ tests) (c : Data) : project T c ∈ tests := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  exact Set.mem_iUnion.mpr ⟨n+1,(⟨T,hn⟩,c),rfl⟩

/-- The finite support of a diagram and an instance of a test. -/
def vars (D : Wires Bits) (L K : List Bits) : Finset Bits :=
  D.image Prod.fst ∪ D.image (fun e => e.2.2) ∪ L.toFinset ∪ K.toFinset

variable {L K : List Bits}

theorem left_var {i : Nat} {y : Bits} (h : (x,i,y) ∈ D) : x ∈ vars D L K := by
  have u : x ∈ D.image Prod.fst := Finset.mem_image.mpr ⟨_,h,rfl⟩
  simp [vars,u]
theorem right_var {i : Nat} {y : Bits} (h : (x,i,y) ∈ D) : y ∈ vars D L K := by
  have u : y ∈ D.image (fun e => e.2.2) := Finset.mem_image.mpr ⟨_,h,rfl⟩
  simp [vars,u]
theorem test_var (h : x ∈ L) : x ∈ vars D L K := by simp [vars,h]
theorem lock_var (h : x ∈ K) : x ∈ vars D L K := by simp [vars,h]

def Frozen (A : Set Bits) (X Y : Values) : Prop := ∀ x ∈ A, Y x = X x

theorem projection (A : Set Bits) (f : Functional D)
    (new : ∀ x i y, (x,i,y) ∈ D → x ∉ A) (K : List Bits) (k : Nat) (U : Values)
    (L : List Bits) {T : Test} (test : T ∈ tests) :
    ∃ (O : List Bits) (V : Test), (∀ x ∈ O, x ∈ A) ∧ V ∈ tests ∧
      ∀ X, Hit V O X ↔ ∃ Y, Frozen A X Y ∧ Fits D Y ∧
        front K Y k = front K U k ∧ Hit T L Y := by
  let S := vars D L K
  let O := (S.filter (· ∈ A)).toList
  have o (x) : x ∈ O ↔ x ∈ S ∧ x ∈ A := by simp [O]
  let a (x : Bits) := S.toList.idxOf x
  let b (i : Nat) := S.toList.getD i (fun _ => false)
  have inv (x) (h : x ∈ S) : b (a x) = x := by
    simp [a,b,List.getD_eq_getElem?_getD,List.getElem?_idxOf (Finset.mem_toList.mpr h)]
  let d := D.image (fun p => (a p.1,p.2.1,a p.2.2))
  have mapF (W : Nat → Bits) (R : List Bits) (n : Nat) :
      front (R.map a) W n = front R (W ∘ a) n := by simp [front,Function.comp_def]
  let c : Data := (O.map a,L.map a,d,K.map a,k,front K U k)
  refine ⟨O,project T c,fun x h => ((o x).mp h).2,project_test test c,fun X => ?_⟩
  constructor
  · rintro ⟨n,m,W,l,eq,g,locks,j,jm,hj⟩
    change front (O.map a) W m = _ at eq
    change front (K.map a) W k = _ at locks
    change front (L.map a) W j ∈ T at hj
    rw [mapF] at eq locks hj
    let Z := W ∘ a
    have agrees (x) (hx : x ∈ O) : Agree m (X x) (Z x) := by
      have e := List.map_inj_left.mp eq x hx
      have mn := congrArg List.length e
      simp only [start_length] at mn
      subst n
      exact front_iff.mp eq.symm x hx
    have gZ : Fits D Z := by
      intro x i y h t
      exact g _ i _ (Finset.mem_image.mpr ⟨_,h,rfl⟩) t
    let B : Values := fun x => if x ∈ A then X x else Z x
    have gS : ∀ x ∈ S, Agree m (solve D B x) (Z x) := by
      intro x hx i hi
      refine unchanged (Y:=Z) (fun y n => y ∈ S ∧ n < m) ?_ ?_ x i ⟨hx,hi⟩
      · intro y n u
        unfold B
        split
        · rename_i ya; exact agrees y ((o y).mpr ⟨u.1,ya⟩) n u.2
        · rfl
      · intro y i z h t u
        exact ⟨⟨right_var h,lt_trans (lt_col ..) u.2⟩,gZ _ _ _ h t⟩
    refine ⟨solve D B,?_,solves f B,?_,j,?_⟩
    · intro x hx
      rw [solve_unwired (fun i y h => new x i y h hx)]
      simp [B,hx]
    · exact (front_iff.mpr (fun x hx => (gS x (lock_var hx)).down l)).trans locks
    · rw [(front_iff (Y:=solve D B) (W:=Z) (L:=L)).mpr
        (fun x hx => (gS x (test_var hx)).down jm)]
      exact hj
  · rintro ⟨Y,old,g,locks,j,hj⟩
    let W := Y ∘ b
    have agree (x) (h : x ∈ S) : W (a x) = Y x := congrArg Y (inv x h)
    have ident (R : List Bits) (hr : ∀ x ∈ R, x ∈ S) (n) :
        front (R.map a) W n = front R Y n := by
      rw [mapF]
      exact List.map_inj_left.mpr fun x hx => congrArg (fun y => start y n) (agree x (hr x hx))
    refine ⟨max k j, max k j, W,le_max_left ..,?_,?_,?_,j,le_max_right ..,?_⟩
    · rw [ident O (fun x hx => ((o x).mp hx).1)]
      exact List.map_inj_left.mpr fun x hx =>
        congrArg (fun y => start y _) (old x ((o x).mp hx).2)
    · intro x i y h n
      obtain ⟨⟨u,v,w⟩,hv,e⟩ := Finset.mem_image.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      rw [agree _ (left_var hv),agree _ (right_var hv)]
      exact g _ _ _ hv n
    · exact (ident K (fun x hx => lock_var hx) k).trans locks
    · rwa [ident L (fun x hx => test_var hx)]

end Sacks.Diagram
