import Sacks.Forcing
import Sacks.Extension
import Sacks.Statement

/-! The countably closed tree of countable sequences of reals, ordered
by end extension. We use the countable initial segments of a well-order
of Cantor space, keeping the whole forcing in universe zero. -/

set_option autoImplicit false
noncomputable section
namespace Sacks.Collapse
open Classical

structure Time where
  bits : Bits

instance : LinearOrder Time := linearOrderOfSTO WellOrderingRel

theorem wf : WellFounded ((· < ·) : Time → Time → Prop) :=
  IsWellFounded.wf (r:=WellOrderingRel)

theorem omitted {A : Set Time} (c : A.Countable) : Aᶜ.Nonempty := by
  by_contra h
  have full (x : Time) : x ∈ A := by
    by_contra m
    exact h ⟨x,m⟩
  obtain ⟨f,hf⟩ := c.exists_eq_range ⟨⟨fun _ => false⟩,full _⟩
  let x := Time.mk fun i => !(f i).bits i
  obtain ⟨n,e⟩ := Set.mem_range.mp (hf ▸ full x : x ∈ Set.range f)
  have k := congrArg (fun y : Time => y.bits n) e
  change (f n).bits n = !(f n).bits n at k
  simp at k

@[ext] structure Node where
  dom : Set Time
  c : dom.Countable
  lower : IsLowerSet dom
  label : Time → Bits
  off : ∀ i ∉ dom, label i = fun _ => false

namespace Node

def root : Node where
  dom := ∅
  c := Set.countable_empty
  lower := isLowerSet_empty
  label _ _ := false
  off _ _ := rfl

instance : Inhabited Node := ⟨root⟩

instance : PartialOrder Node where
  le q p := p.dom ⊆ q.dom ∧ ∀ i ∈ p.dom, q.label i = p.label i
  le_refl _ := ⟨Set.Subset.rfl,fun _ _ => rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,fun i hi => (h.2 i (g.1 hi)).trans (g.2 i hi)⟩
  le_antisymm p q h g := by
    apply Node.ext (Set.Subset.antisymm g.1 h.1)
    funext i
    by_cases t : i ∈ q.dom
    · exact h.2 i t
    · rw [q.off i t,p.off i (fun m => t (g.1 m))]

def len (p : Node) : Time := wf.min _ (omitted p.c)

theorem len_out (p : Node) : p.len ∉ p.dom := wf.min_mem _ (omitted p.c)

theorem mem_iff {p : Node} {i : Time} : i ∈ p.dom ↔ i < p.len := by
  constructor
  · exact fun h => lt_of_not_ge (fun l => p.len_out (p.lower l h))
  · intro h
    by_contra f
    exact wf.not_lt_min p.domᶜ f h

variable {p q r : Node}

theorem dom_le (l : p.len ≤ q.len) : p.dom ⊆ q.dom :=
  fun _ h => mem_iff.mpr (lt_of_lt_of_le (mem_iff.mp h) l)

theorem len_le (h : q ≤ p) : p.len ≤ q.len :=
  le_of_not_gt fun l => q.len_out (h.1 (mem_iff.mpr l))

theorem len_lt (h : q < p) : p.len < q.len := by
  apply lt_of_not_ge
  intro l
  exact h.not_ge ⟨dom_le l,fun i hi => (h.le.2 i (dom_le l hi)).symm⟩

theorem related (h : r ≤ p) (g : r ≤ q) (l : p.len ≤ q.len) : q ≤ p :=
  ⟨dom_le l,fun _ hi => (g.2 _ (dom_le l hi)).symm.trans (h.2 _ hi)⟩

theorem chain (h : r ≤ p) (g : r ≤ q) : p ≤ q ∨ q ≤ p :=
  (le_total q.len p.len).imp (related g h) (related h g)

theorem count (p : Node) : Countable {q : Node // p < q} := by
  have := p.c.to_subtype
  let f : {q : Node // p < q} → p.dom :=
    fun q => ⟨q.val.len,mem_iff.mpr (len_lt q.property)⟩
  apply Function.Injective.countable (f:=f)
  intro q r e
  have l : q.val.len = r.val.len := congrArg Subtype.val e
  exact Subtype.ext (le_antisymm
    (related r.property.le q.property.le l.ge) (related q.property.le r.property.le l.le))

theorem founded : WellFounded (fun p q : Node => q < p) :=
  (wf.onFun (f:=Node.len)).mono fun _ _ h => len_lt h

theorem append (p : Node) (x : Bits) : ∃ q ≤ p, x ∈ q.label '' q.dom := by
  let q : Node := {
    dom := insert p.len p.dom
    c := p.c.insert _
    lower := by
      intro i j h g
      rcases g with rfl|g
      · rcases h.eq_or_lt with rfl|l
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (mem_iff.mpr l)
      · exact Set.mem_insert_of_mem _ (p.lower h g)
    label := fun i => if i = p.len then x else p.label i
    off := by
      intro i hi
      simp only [Set.mem_insert_iff,not_or] at hi
      rw [if_neg hi.1,p.off _ hi.2] }
  refine ⟨q,⟨Set.subset_insert ..,fun i hi => ?_⟩,p.len,Set.mem_insert ..,?_⟩
  · exact if_neg (mem_iff.mp hi).ne
  · exact if_pos rfl

theorem closed (s : Nat → Node) (h : Antitone s) : ∃ q, ∀ n, q ≤ s n := by
  let A := ⋃ n, (s n).dom
  let f (i : Time) := if e : ∃ n, i ∈ (s n).dom then (s e.choose).label i else fun _ => false
  let q : Node := {
    dom := A
    c := Set.countable_iUnion fun n => (s n).c
    lower := isLowerSet_iUnion fun n => (s n).lower
    label := f
    off := fun i hi => dif_neg (fun t => hi (Set.mem_iUnion.mpr t)) }
  refine ⟨q,fun n => ⟨Set.subset_iUnion (fun n => (s n).dom) n,fun i hi => ?_⟩⟩
  have e : ∃ n, i ∈ (s n).dom := ⟨n,hi⟩
  change f i = _
  rw [show f i = (s e.choose).label i from dif_pos e]
  exact ((h (le_max_left e.choose n)).2 i e.choose_spec).symm.trans
    ((h (le_max_right e.choose n)).2 i hi)

end Node

abbrev B := RO Node

variable {p q : Node}

theorem settle {I : Type} [Countable I] (a : I → B) (p : Node) :
    ∃ q ≤ p, ∀ i, cone q ≤ a i ∨ cone q ≤ (a i)ᶜ := by
  obtain ⟨s,g,l,h⟩ := denseChain p (fun i q => cone q ≤ a i ∨ cone q ≤ (a i)ᶜ)
    (fun i q => cone_decide _ _)
  obtain ⟨q,t⟩ := Node.closed s l
  refine ⟨q,g ▸ t 0,fun i => ?_⟩
  obtain ⟨n,hn⟩ := h i
  exact hn.imp (cone_mono (t n)).trans (cone_mono (t n)).trans

theorem ground (x : RealB B) (p : Node) :
    ∃ q ≤ p, ∃ y : Bits, cone q ≤ (x ≈ᵣ fixed y) := by
  obtain ⟨q,l,h⟩ := settle x p
  let y : Bits := fun i => decide (cone q ≤ x i)
  refine ⟨q,l,y,same_iff.mpr ?_⟩
  intro i a ha
  by_cases g : cone q ≤ x i
  · simp [fixed,y,g,ha.trans g]
  · have t := (h i).resolve_left g
    simp only [fixed,y,decide_eq_false g,Bool.false_eq_true,if_false]
    exact ⟨fun u => (le_inf u (ha.trans t)).trans (by simp),fun u => u.trans bot_le⟩

theorem fixed_inj {C : Type} [CompleteBooleanAlgebra C] {b : C} {x y : Bits}
    (n : b ≠ ⊥) (h : b ≤ (fixed x ≈ᵣ fixed y)) : x = y := by
  funext i
  exact unique_bit n ((bit_same h i (x i)).mp (fixed_bit i)) (fixed_bit i)

def row0 (x : Bits) (i : Nat) : Bits := fun j => x (Nat.pair i j)

theorem row_fixed (x : Bits) (i : Nat) (C : Type) [CompleteBooleanAlgebra C] :
    row (fixed (B:=C) x) i = fixed (row0 x i) := rfl

variable (R : RelB B)

def rel (p : Node) (x y : Bits) : Prop := cone p ≤ R (fixed x) (fixed y)
def preds (p : Node) (x : Bits) := { y | rel R p y x }
def Known (p : Node) (x : Bits) : Prop :=
  (preds R p x).Countable ∧ ∀ y, rel R p y x ∨ cone p ≤ (R (fixed y) (fixed x))ᶜ

theorem settle_one (h : cone p ≤ hypothesis R) (x : Bits) :
    ∃ q ≤ p, Known R q x := by
  obtain ⟨r,l,s,hs⟩ := cone_pick (order_countable h (fixed x))
  obtain ⟨t,j,w,hw⟩ := ground s r
  obtain ⟨q,k,a⟩ := settle (fun i => R (fixed (row0 w i)) (fixed x)) t
  have outside (y) (m : y ∉ Set.range (row0 w)) : cone q ≤ (R (fixed y) (fixed x))ᶜ := by
    apply cone_not
    intro v b u
    have d := cone_mono (b.trans k)
    have e := covered ((d.trans (cone_mono j)).trans hs) u
    obtain ⟨i,c,f,cn,g⟩ := pickB (cone_ne v) e
    have z := same_trans g (row_same ((f.trans d).trans hw) i)
    exact m ⟨i,(fixed_inj (y:=row0 w i) cn z).symm⟩
  refine ⟨q,(k.trans j).trans l,(Set.countable_range (row0 w)).mono ?_,?_⟩
  · intro y hy
    by_contra m
    exact impossible (cone_ne q) hy (outside y m)
  · intro y
    by_cases m : y ∈ Set.range (row0 w)
    · obtain ⟨i,rfl⟩ := m
      exact a i
    · exact Or.inr (outside _ m)

variable {R} {x y : Bits}

theorem rel_mono (l : q ≤ p) (h : rel R p x y) : rel R q x y :=
  (cone_mono l).trans h

theorem reflect (l : q ≤ p) (k : Known R p y) (h : rel R q x y) : rel R p x y :=
  (k.2 x).resolve_right fun t => impossible (cone_ne q) h ((cone_mono l).trans t)

theorem Known.mono (h : Known R p x) (l : q ≤ p) : Known R q x :=
  ⟨h.1.mono (fun _ u => reflect l h u),
   fun y => (h.2 y).imp (rel_mono l) (cone_mono l).trans⟩

variable (R)

def ready (p : Node) (x : Bits) : Prop :=
  cone p ≤ hypothesis R ∧ x ∈ p.label '' p.dom ∧ Known R p x ∧
    ∀ y, rel R p y x → Known R p y

def domain (p : Node) : Set Bits := {y | ∃ x, ready R p x ∧ rel R p y x}

theorem dense_domain (h : cone p ≤ hypothesis R) (x : Bits) :
    ∃ q ≤ p, x ∈ domain R q := by
  obtain ⟨r,l,u⟩ := settle_one R h x
  have := u.1.to_subtype
  have d (y : preds R r x) (s : Node) : ∃ t ≤ s, t ≤ r → Known R t y := by
    by_cases g : s ≤ r
    · obtain ⟨t,a,b⟩ := settle_one R ((cone_mono (g.trans l)).trans h) y
      exact ⟨t,a,fun _ => b⟩
    · exact ⟨s,le_rfl,fun v => (g v).elim⟩
  obtain ⟨s,t,v,w⟩ := denseChain r (fun y q => q ≤ r →
    Known R q (y : preds R r x)) d
  obtain ⟨a,b⟩ := Node.closed s v
  obtain ⟨q,k,g⟩ := a.append x
  have ltR (n) : s n ≤ r := t ▸ v (Nat.zero_le n)
  have e := (k.trans (b 0)).trans (ltR 0)
  have f := (cone_mono (e.trans l)).trans h
  refine ⟨q,e.trans l,x,⟨f,g,u.mono e,?_⟩,order_refl f _⟩
  intro y hy
  obtain ⟨n,hn⟩ := w ⟨y,reflect e u hy⟩
  exact (hn (ltR n)).mono (k.trans (b n))

theorem dom_count (p : Node) : (domain R p).Countable := by
  have c : {x | ready R p x}.Countable :=
    (p.c.image p.label).mono (fun _ h => h.2.1)
  have e : domain R p = ⋃ x ∈ {x | ready R p x}, preds R p x := by
    ext; simp [domain,preds]
  rw [e]
  exact c.biUnion fun x h => h.2.2.1.1

variable {R}

theorem of_dom (h : x ∈ domain R p) : cone p ≤ hypothesis R ∧ Known R p x := by
  obtain ⟨y,g,e⟩ := h
  exact ⟨g.1,g.2.2.2 x e⟩

theorem monotone (l : q ≤ p) : domain R p ⊆ domain R q := by
  rintro y ⟨x,⟨h,⟨i,m,t⟩,g,u⟩,e⟩
  exact ⟨x,⟨(cone_mono l).trans h,⟨i,l.1 m,(l.2 i m).trans t⟩,g.mono l,
    fun z a => (u z (reflect l g a)).mono l⟩,rel_mono l e⟩

theorem downward (l : q ≤ p) (h : y ∈ domain R p) (r : rel R q x y) :
    x ∈ domain R p := by
  have g := of_dom h
  obtain ⟨z,a,b⟩ := h
  exact ⟨z,a,order_trans g.1 (reflect l g.2 r) b⟩

theorem laws (R : RelB B) (p : Node) : Diagram.Laws (domain R p) (rel R p) :=
  ⟨fun _ h => order_refl (of_dom h).1 _,fun _ h _ _ _ _ a b => order_trans (of_dom h).1 a b⟩

end Sacks.Collapse
