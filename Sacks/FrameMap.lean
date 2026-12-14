import Sacks.Groups

/-!
Make one countable chart for the twelve groups. Its coordinates outside
the common root have unique owners. At a private bottom coordinate the
mate operation exchanges the corresponding inputs of two groups. All
other coordinates are fixed.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Matching
open Classical Cond

variable {p : P} {F : Pattern (cone p) Blocks.Label}

structure Stage (F : Pattern (cone p) Blocks.Label) where
  D : Selection F
  C : Chart I
  q : P
  sub : ∀ c, q ≤ (D.g c).q
  eq : ∀ c, ∀ i ∈ (D.g c).S, q i = (D.g c).q i
  all : ∀ c, (D.g c).S ⊆ C.S

theorem stage (F : Pattern (cone p) Blocks.Label) : Nonempty (Stage F) := by
  obtain ⟨D⟩ := select F
  have over (c d) (i) (u : i ∈ (D.g c).S) (w : i ∈ (D.g d).S) :
      (D.g c).q i = (D.g d).q i := by
    by_cases h : c = d
    · rw [h]
    exact D.trees _ _ _ (D.disj _ _ h ⟨u,w⟩)
  obtain ⟨q,l,s,t⟩ := combine (fun c => (D.g c).q)
    (fun c d i u v => over _ _ i ((D.g c).supp u) ((D.g d).supp v))
  obtain ⟨C,h⟩ := Chart.useSet _ (Set.countable_iUnion (fun c => (D.g c).ct))
  refine ⟨D,C,q,l,?_,fun c => by rw [h]; exact Set.subset_iUnion (fun j => (D.g j).S) c⟩
  intro c i hi
  by_cases u : i ∈ q.supp
  · obtain ⟨d,w⟩ := Set.mem_iUnion.mp (s u)
    exact (t d i w).trans (over d c i ((D.g d).supp w) hi)
  · exact (outside u).trans (outside (fun m => u (supp_mono (l c) m))).symm

namespace Stage
variable (H : Stage F)

abbrev g := H.D.g
abbrev a (c : Channel) (n : Nat) := (H.g c).a n
abbrev pos := H.C.addr

theorem le : H.q ≤ p := (H.sub ((0,false),false)).trans (Group.sub _)

theorem atLeaf (c : Channel) (n : Nat) : (H.a c n).S ⊆ H.C.S :=
  ((H.g c).leaf n).trans (H.all c)

def Own (k : Nat) (s : Slot) : Prop :=
  ∃ b i, i ∈ (H.g (s,b)).S ∧ i ∉ H.D.T ∧ H.pos i = k

def owner (k : Nat) : Option Slot :=
  if h : ∃ s, H.Own k s then some h.choose else none

theorem own_at {k : Nat} {s : Slot} (h : H.Own k s) : H.owner k = some s := by
  have u : ∃ t, H.Own k t := ⟨s,h⟩
  rw [owner,dif_pos u]
  obtain ⟨b,i,hi,v,rfl⟩ := h
  obtain ⟨d,j,hj,_,e⟩ := u.choose_spec
  have t : j = i := H.C.inj (H.all _ hj) (H.all _ hi) e
  subst j
  have w : (u.choose,d) = (s,b) := by_contra fun ne => v (H.D.disj _ _ ne ⟨hj,hi⟩)
  exact congrArg some (Prod.mk.inj w).1

def Pair (s : Slot) (n k l : Nat) : Prop :=
  ∃ b i j, i ∈ (H.a (s,b) n).S \ H.D.R ∧ j ∈ (H.a (s,!b) n).S \ H.D.R ∧
    (H.a (s,b) n).addr i = (H.a (s,!b) n).addr j ∧ H.pos i = k ∧ H.pos j = l

theorem sym {s n k l} (h : H.Pair s n k l) : H.Pair s n l k := by
  obtain ⟨b,i,j,u,v,g,e,t⟩ := h
  refine ⟨!b,j,i,v,?_⟩
  rw [Bool.not_not]
  exact ⟨u,g.symm,t,e⟩

theorem unique {s n m k l r} (h : H.Pair s n k l) (z : H.Pair s m k r) :
    n = m ∧ l = r := by
  obtain ⟨b,i,j,u,v,g,rfl,rfl⟩ := h
  obtain ⟨d,x,y,w,t,e,f,rfl⟩ := z
  have hx : x = i := H.C.inj (H.atLeaf _ _ w.1) (H.atLeaf _ _ u.1) f
  subst x
  obtain ⟨eq,rfl⟩ := H.D.sep _ _ _ _ i u.1 w.1 u.2
  obtain rfl := (Prod.mk.inj eq).2
  have jEq := (H.a (s,!b) n).inj v.1 t.1 (g.symm.trans e)
  exact ⟨rfl,congrArg _ jEq⟩

def mate (s : Slot) (n k : Nat) : Nat :=
  if u : ∃ l, H.Pair s n k l then u.choose else k

theorem mate_of {s n k l} (h : H.Pair s n k l) : H.mate s n k = l := by
  have u : ∃ j, H.Pair s n k j := ⟨_,h⟩
  rw [mate,dif_pos u]
  exact (H.unique u.choose_spec h).2

theorem pair_of {s n k} (h : H.mate s n k ≠ k) : H.Pair s n k (H.mate s n k) := by
  unfold mate at *
  split
  · exact Exists.choose_spec _
  · rename_i g; exact (h (dif_neg g)).elim

def layout : Layout where
  owner := H.owner
  mate := H.mate
  flip s n k := by
    by_cases h : H.mate s n k = k
    · rw [h,h]
    · exact H.mate_of (H.sym (H.pair_of h))
  owns s n k h := by
    obtain ⟨b,i,j,u,_,_,e,_⟩ := H.pair_of h
    exact H.own_at ⟨b,i,(H.g _).leaf _ u.1,fun g => u.2 (H.D.fresh _ _ _ u.1 g),e⟩
  disjoint _ _ _ _ u v := (H.unique (H.pair_of u) (H.pair_of v)).1

theorem active (c : Channel) {i : I} (h : i ∈ (H.g c).S) :
    H.layout.active c.1 (H.pos i) := by
  by_cases t : i ∈ H.D.T
  · left
    have no : ¬∃ s, H.Own (H.pos i) s := by
      rintro ⟨s,b,j,u,v,e⟩
      exact v ((H.C.inj (H.all _ u) (H.all _ h) e).symm ▸ t)
    exact dif_neg no
  · exact Or.inr (H.own_at ⟨c.2,i,h,t,rfl⟩)

theorem common (s : Slot) (n : Nat) (x : Point) (h : H.layout.Diag s n x) :
    (H.a (s,false) n).r.f (H.C.place H.q x) = (H.a (s,true) n).r.f (H.C.place H.q x) := by
  refine Leaf.matched (H.D.same _ _ _ _) _ _ ?_
  intro i hi j hj e
  by_cases t : i ∈ H.D.R
  · have g := H.D.addr (s,false) (s,true) n n i t
    rw [(H.a (s,true) n).inj (H.D.root _ _ t) hj (g.symm.trans e)]
  have u : j ∉ H.D.R := by
    intro b
    have g := H.D.addr (s,false) (s,true) n n j b
    exact t ((H.a (s,false) n).inj hi (H.D.root _ _ b) (e.trans g.symm) |>.symm ▸ b)
  have pair : H.Pair s n (H.pos i) (H.pos j) := ⟨false,i,j,⟨hi,t⟩,⟨hj,u⟩,e,rfl,rfl⟩
  have eq : x (H.pos i) = x (H.pos j) := (h _).trans (congrArg x (H.mate_of pair))
  have shape : (H.a (s,false) n).shape H.D.R (H.g (s,false)).q ((H.a (s,false) n).addr i)
      = (H.a (s,true) n).shape H.D.R (H.g (s,true)).q ((H.a (s,false) n).addr i) :=
    congrFun (H.D.shapes _ _ n) _
  rw [Leaf.shape_at _ _ ⟨hi,t⟩,e,Leaf.shape_at _ _ ⟨hj,u⟩] at shape
  have same : H.q i = H.q j := (H.eq _ _ ((H.g _).leaf _ hi)).trans
    (shape.trans (H.eq _ _ ((H.g _).leaf _ hj)).symm)
  change (H.q i).param (x (H.pos i)) = (H.q j).param (x (H.pos j))
  rw [eq,same]

end Stage
end Sacks.Matching
