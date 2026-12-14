import Sacks.Match

/-!
Arrange the bottom readings in disjoint infinite sequences. For each
sequence continuously read a middle real and the list of program indices
witnessing the reductions to it. Thin a second time after doing this.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Matching
open Cardinal Classical Cond

variable {p q : P} {F : Pattern (cone p) Blocks.Label} {A : Type}

def seq {X : Xs} (a : Nat → Leaf X) : Series B := fun n => Blocks.Label (a n).id

structure Group (F : Pattern (cone p) Blocks.Label) where
  a : Nat → Leaf F.x
  q : P
  sub : q ≤ p
  le : ∀ n, q ≤ (a n).p
  br : RealRead q (F.b (seq a))
  ir : Reading q (fun n e => computes e (F.x (a n).id) (F.b (seq a)))

namespace Group
variable (g : Group F)

abbrev base := ⋃ n, (g.a n).S
abbrev S := g.base ∪ (g.br.S ∪ g.ir.S)

theorem ct : g.S.Countable :=
  (Set.countable_iUnion (fun n => (g.a n).r.ct)).union (g.br.ct.union g.ir.ct)

theorem supp : g.q.supp ⊆ g.S := fun _ h => .inr (.inl (g.br.supp h))

theorem leaf (n : Nat) : (g.a n).S ⊆ g.S := fun _ h => .inl (Set.mem_iUnion.mpr ⟨n,h⟩)

def color (T : Set I) (i : T) := (g.q i.val,decide (i.val ∈ g.base))

def shape (R : Set I) (n k : Nat) := (g.a n).shape R g.q k

theorem make (F : Pattern (cone p) Blocks.Label) (a : Nat → Leaf F.x)
    (below : ∀ j, (a j).p ≤ p)
    (meet : ∀ j k i, i ∈ (a j).S → i ∈ (a k).S → (a j).p i = (a k).p i) :
    ∃ g : Group F, g.a = a := by
  obtain ⟨u,l,_,_⟩ := combine (fun j => (a j).p)
    (fun j k i h t => meet j k i ((a j).r.supp h) ((a k).r.supp t))
  have b := (l 0).trans (below 0)
  obtain ⟨v,m,⟨r⟩⟩ := real_read u (F.b (seq a))
  have h (n : Nat) : cone v ≤ ⨆ e, computes e (F.x (a n).id) (F.b (seq a)) :=
    (cone_mono (m.trans b)).trans (F.entry _ _ n rfl)
  obtain ⟨w,k,⟨s⟩⟩ := reading v _ h
  -- The middle reading must still contain the enlarged support.
  let r' : RealRead w (F.b (seq a)) := {
    S := r.S ∪ w.supp
    ct := r.ct.union w.ct
    supp := Set.subset_union_right
    f := r.f
    dep := fun n => by
      obtain ⟨K,d,t,u⟩ := r.dep n
      exact ⟨K,d,t.trans Set.subset_union_left,u⟩
    sound := fun n z l' => r.sound n z (l'.trans k) }
  exact ⟨⟨a,w,(k.trans m).trans b,fun j => (k.trans m).trans (l j),r',s⟩,rfl⟩
end Group

/-- The first root is shared by every leaf, even across groups. -/
structure Bank (F : Pattern (cone p) Blocks.Label) (A : Type) where
  R : Set I
  g : A → Group F
  uniq : ∀ j k n m, ((g j).a n).id = ((g k).a m).id → j = k ∧ n = m
  root : ∀ j n, R ⊆ ((g j).a n).S
  sep : ∀ j k n m i, i ∈ ((g j).a n).S → i ∈ ((g k).a m).S → i ∉ R → j = k ∧ n = m
  addr : ∀ j k n m, ∀ i ∈ R, ((g j).a n).addr i = ((g k).a m).addr i
  same : ∀ j k n m, ((g j).a n).code = ((g k).a m).code

theorem bank (F : Pattern (cone p) Blocks.Label) :
    ∃ A : Type, continuum < #A ∧ Nonempty (Bank F A) := by
  obtain ⟨A,m,⟨d⟩⟩ := first p F.x
  obtain ⟨f⟩ := split_large m
  have make (j : A) : ∃ g : Group F, g.a = fun n => d.a (f (j,n)) := by
    apply Group.make _ _ (fun _ => d.below _)
    intro n k i u v
    by_cases e : n = k
    · rw [e]
    have t := d.sep _ _ (fun a => e (Prod.mk.inj (f.injective a)).2) (show
      i ∈ (d.a (f (j,n))).S ∩ (d.a (f (j,k))).S from ⟨u,v⟩)
    exact (d.onRoot _ _ _ t).1
  choose g hg using make
  refine ⟨A,m,⟨d.R,g,?_,?_,?_,?_,?_⟩⟩
  · intro j k n t h
    rw [hg,hg] at h
    exact Prod.mk.inj (f.injective (d.idx h))
  · intro j n; rw [hg]; exact d.root _
  · intro j k n t i hi hj u
    rw [hg] at hi hj
    exact Prod.mk.inj (f.injective (by_contra fun ne => u (d.sep _ _ ne ⟨hi,hj⟩)))
  · intro j k n t i hi; rw [hg,hg]; exact (d.onRoot _ _ i hi).2
  · intro j k n t; rw [hg,hg]; exact d.same _ _

/-- In the selected groups the strengthened private trees match and no
private bottom coordinate has been absorbed by the second root. -/
structure Selection (F : Pattern (cone p) Blocks.Label) extends Bank F Channel where
  T : Set I
  disj : ∀ c d, c ≠ d → (g c).S ∩ (g d).S ⊆ T
  trees : ∀ c d, ∀ i ∈ T, (g c).q i = (g d).q i
  fresh : ∀ c n i, i ∈ ((g c).a n).S → i ∈ T → i ∈ R
  shapes : ∀ c d n, (g c).shape R n = (g d).shape R n

theorem select (F : Pattern (cone p) Blocks.Label) : Nonempty (Selection F) := by
  obtain ⟨A,m,⟨D⟩⟩ := bank F
  obtain ⟨U,b,T,ct,_,v⟩ := delta m (fun j => (D.g j).S) (fun j => (D.g j).ct)
  have := ct.to_subtype
  obtain ⟨V,h,e⟩ := thin b (fun j : U => ((D.g j).color T,(D.g j).shape D.R))
    (small_prod (small_fun (small_prod Tree.small (small_countable _)))
      (small_fun (small_fun Tree.small)))
  have := large_infinite h
  obtain ⟨num,hn⟩ := Countable.exists_injective_nat Channel
  let L (c : Channel) : V := Infinite.natEmbedding V (num c)
  let f (c : Channel) : A := (L c).val.val
  have inj : Function.Injective f := fun _ _ eq => hn ((Infinite.natEmbedding V).injective
    (Subtype.ext (Subtype.ext eq)))
  have col (c d : Channel) := Prod.mk.inj (e _ (L c).property _ (L d).property)
  let H : Bank F Channel := {
    R := D.R
    g := fun c => D.g (f c)
    uniq := fun c d n t eq => (D.uniq _ _ _ _ eq).imp (fun a => inj a) id
    root := fun _ => D.root _
    sep := fun c d n t i u w z => (D.sep _ _ _ _ i u w z).imp (fun a => inj a) id
    addr := fun _ _ => D.addr _ _
    same := fun _ _ => D.same _ _ }
  refine ⟨H,T,fun c d ne => v (L c).val.property (L d).val.property
    (fun g => ne (inj g)),?_,?_,fun c d n => congrFun (col c d).2 n⟩
  · intro c d i hi
    exact (Prod.mk.inj (congrFun (col c d).1 ⟨i,hi⟩)).1
  · intro c n i hi t
    let d : Channel := (c.1,!c.2)
    have ne : c ≠ d := by
      intro he
      have h' : c.2 = !c.2 := congrArg Prod.snd he
      simp at h'
    have eq : decide (i ∈ (H.g c).base) = decide (i ∈ (H.g d).base) :=
      (Prod.mk.inj (congrFun (col c d).1 ⟨i,t⟩)).2
    have u : i ∈ (H.g d).base := of_decide_eq_true (eq.symm.trans
      (decide_eq_true (Set.mem_iUnion.mpr ⟨n,hi⟩)))
    obtain ⟨k,w⟩ := Set.mem_iUnion.mp u
    exact by_contra fun z => ne (H.sep _ _ _ _ i hi w z).1

end Sacks.Matching
