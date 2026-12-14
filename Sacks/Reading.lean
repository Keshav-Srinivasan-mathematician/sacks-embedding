import Sacks.Splice

/-! Continuous reading by fusion. A finite set of factors and a common
prefix length are protected at each round. A growing enumeration ensures
that every new support coordinate is eventually protected. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Classical

namespace Tree

def approx (T : Tree) (n : Nat) : Front where
  h := n
  depth := n
  ok x := ∃ y ∈ T.val, Agree n y x
  nonempty := ⟨_,_,T.mem,Agree.refl _ _⟩
  clopen := by
    rintro _ _ ⟨y,h,g⟩ e
    exact ⟨y,h,g.trans e⟩

theorem push_approx {T U : Tree} {m n : Nat} (g : U ≤ T) (l : m ≤ n)
    (h : ∀ x ∈ T.val, ∃ y ∈ U.val, Agree m x y) :
    (T.approx m).Push (U.approx n) := by
  refine ⟨l,?_,?_⟩
  · rintro x ⟨y,hy,e⟩
    exact ⟨y,g hy,e.down l⟩
  · rintro x ⟨y,hy,e⟩
    obtain ⟨z,hz,d⟩ := h _ hy
    exact ⟨z,⟨_,hz,Agree.refl _ _⟩,e.symm.trans d⟩

theorem grow_approx (T U : Tree) {m n k : Nat} (l : m ≤ n) (u : k < n)
    (h : ∀ x ∈ U.val, ∃ y ∈ U.val, Agree m x y ∧ ¬Agree n x y) :
    (T.approx m).Grows (U.approx n) k := by
  refine ⟨u,?_⟩
  rintro x ⟨z,hz,c⟩
  obtain ⟨y,hy,d,e⟩ := h z hz
  exact ⟨y,⟨_,hy,Agree.refl _ _⟩,(c.symm.down l).trans d,fun w => e (c.trans w)⟩

theorem fusion (T : Nat → Tree) (h : Nat → Nat) (l : Antitone T)
    (step : ∀ k, (T k).approx (h k) |>.Push ((T (k+1)).approx (h (k+1))))
    (grow : ∀ k, ((T k).approx (h k)).Grows ((T (k+1)).approx (h (k+1))) k) :
    ∃ U : Tree, ∀ n, U ≤ T n := by
  let v := fun k => (T k).approx (h k)
  have g := Fusion.perfect (v:=v) step (fun m => ⟨m,le_rfl,grow m⟩)
  refine ⟨⟨_,g⟩,fun n x a => ?_⟩
  by_contra no
  obtain ⟨m,w⟩ := (T n).property.closed x no
  let k := max m n
  obtain ⟨y,hy,e⟩ := a (k+1)
  have u : m ≤ h (k+1) := (le_max_left ..).trans (grow k).1.le
  exact w y (e.symm.down u) (l (Nat.le_succ_of_le (le_max_right ..)) hy)

end Tree

namespace Cond
variable {I D : Type}

def lists (p : Cond I) : Nat → Finset I :=
  let a := p.ct.toEncodable
  fun n => ((Finset.range n).image (@Encodable.decode p.supp a)).biUnion
    (fun x => x.elim ∅ (fun i => {i.val}))

theorem lists_ok (p : Cond I) (i : I) (h : i ∈ p.supp) :
    ∃ n, ∀ k ≥ n, i ∈ p.lists k := by
  letI : Encodable p.supp := p.ct.toEncodable
  refine ⟨Encodable.encode (⟨i,h⟩ : p.supp) + 1,fun k l => ?_⟩
  exact Finset.mem_biUnion.mpr
    ⟨some ⟨i,h⟩,Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr l,Encodable.encodek _⟩,
      Finset.mem_singleton_self _⟩

structure Round (I : Type) where
  p : Cond I
  K : Finset I
  h : Nat
  book : Nat → Finset I
  recorded : ∀ i ∈ p.supp, ∃ n, ∀ k ≥ n, i ∈ book k

namespace Round

def init (p : Cond I) : Round I := ⟨p,∅,0,p.lists,p.lists_ok⟩

structure Next (n : Nat) (s t : Round I) : Prop where
  protect : Protect s.K s.h s.p t.p
  dom : s.K ⊆ t.K
  listed : s.book n ⊆ t.K
  remember : ∀ k, s.book k ⊆ t.book k
  height : s.h ≤ t.h
  tall : n < t.h
  split : ∀ i ∈ s.K, ∀ x ∈ (t.p i).val, ∃ y ∈ (t.p i).val, Agree s.h x y ∧ ¬Agree t.h x y

theorem make (s : Round I) (n : Nat) (q : Cond I) (g : Protect s.K s.h s.p q) :
    ∃ t, t.p = q ∧ Next n s t := by
  choose depth hd using fun i : s.K => (q i).split_height s.h
  obtain ⟨m,hm⟩ := bounded_nat depth
  let t : Round I := {
    p := q
    K := s.K ∪ s.book n
    h := max (n+1) (max s.h m)
    book := fun k => s.book k ∪ q.lists k
    recorded := by
      intro i hi
      obtain ⟨k,u⟩ := q.lists_ok i hi
      exact ⟨k,fun j l => Finset.mem_union_right _ (u _ l)⟩ }
  refine ⟨t,rfl,g,Finset.subset_union_left,Finset.subset_union_right,
    fun _ => Finset.subset_union_left,(le_max_left ..).trans (le_max_right ..),Nat.lt_of_succ_le (le_max_left ..),?_⟩
  intro i hi x hx
  obtain ⟨y,hy,a,e⟩ := hd ⟨i,hi⟩ x hx
  exact ⟨y,hy,a,fun c => e (c.down
    ((hm _).trans ((le_max_right ..).trans (le_max_right ..))))⟩

theorem fuse (s : Nat → Round I) (h : ∀ n, Next n (s n) (s (n+1))) :
    ∃ U : Set I, U.Countable ∧ (∀ n, ↑(s n).K ⊆ U) ∧
      ∃ p : Cond I, p.supp ⊆ U ∧ ∀ n, p ≤ (s n).p := by
  let U := ⋃ n, (↑(s n).K : Set I)
  have count : U.Countable := Set.countable_iUnion fun n => (s n).K.finite_toSet.countable
  have l : Antitone fun n => (s n).p := antitone_nat_of_succ_le fun n => (h n).protect.1
  have inc : Monotone fun n => (s n).K := monotone_nat_of_le_succ fun n => (h n).dom
  have kept (k) : Monotone fun n => (s n).book k :=
    monotone_nat_of_le_succ fun n => (h n).remember k
  have cover (n) : (s n).p.supp ⊆ U := by
    intro i hi
    obtain ⟨k,hk⟩ := (s n).recorded i hi
    let m := max n k
    exact Set.mem_iUnion.mpr ⟨m+1,(h m).listed
      (kept m (show n ≤ m from le_max_left ..) (hk m (le_max_right ..)))⟩
  have step (i : I) : ∃ T : Tree, (i ∉ U → T = Tree.full) ∧ ∀ n, T ≤ (s n).p i := by
    by_cases e : i ∈ U
    · obtain ⟨m,hm⟩ := Set.mem_iUnion.mp e
      have a (k : Nat) : i ∈ (s (m+k)).K := inc (Nat.le_add_right ..) hm
      let T (k) := (s (m+k)).p i
      let H (k) := (s (m+k)).h
      have anti : Antitone T := fun _ _ t => l (Nat.add_le_add_left t m) i
      obtain ⟨v,t⟩ := Tree.fusion T H anti
        (fun k => Tree.push_approx ((h _).protect.1 i) (h _).height ((h _).protect.2 i (a k)))
        (fun k => Tree.grow_approx _ _ (h _).height
          (lt_of_le_of_lt (Nat.le_add_left k m) (h _).tall) ((h _).split i (a k)))
      refine ⟨v,fun z => (z (Set.mem_iUnion.mpr ⟨m,hm⟩)).elim,fun n => ?_⟩
      exact (t n).trans (l (Nat.le_add_left n m) i)
    · exact ⟨Tree.full,fun _ => rfl,fun n => (outside (fun u => e (cover n u))).ge⟩
  choose T off sub using step
  exact ⟨U,count,fun n _ e => Set.mem_iUnion.mpr ⟨n,e⟩,
    bounded U count T off,fun i hi => by by_contra g; exact hi (off i g),fun n i => sub i n⟩

end Round

/-- Each digit depends on finitely many input bits in S.
No membership restriction on the two input points is needed. -/
def Depends (S : Set I) (f : World I → D) : Prop :=
  ∃ (K : Finset I) (n : Nat), ↑K ⊆ S ∧ ∀ x y, Close K n x y → f x = f y

/-- A reading for countably many choices from Boolean joins. The join
need not be disjoint, for example when choosing indices of reductions. -/
structure Reading (p : Cond I) (A : Nat → D → RO (Cond I)) where
  S : Set I
  ct : S.Countable
  supp : p.supp ⊆ S
  f : World I → Nat → D
  dep : ∀ n, Depends S (fun x => f x n)
  sound : ∀ n q, q ≤ p → ∀ v, (∀ x, q.In x → f x n = v) → cone q ≤ A n v

variable {p q : Cond I} {A : Nat → D → RO (Cond I)}

theorem reading [Nonempty D] (p : Cond I) (A : Nat → D → RO (Cond I))
    (g : ∀ n, cone p ≤ ⨆ v, A n v) : ∃ q ≤ p, Nonempty (Reading q A) := by
  let R := {s : Round I // s.p ≤ p}
  have step (n : Nat) (s : R) : ∃ t : R, Round.Next n s.val t.val ∧
      ∃ f : World I → D, (∀ x y, Close s.val.K s.val.h x y → f x = f y) ∧
        ∀ x (h : t.val.p.In x), cone (t.val.p.narrow x h s.val.K s.val.h) ≤ A n (f x) := by
    obtain ⟨q,l,f,e,h⟩ := decide_all _ ((cone_mono s.property).trans (g n)) s.val.K s.val.h
    obtain ⟨t,u,v⟩ := s.val.make n q l
    subst q
    exact ⟨⟨t,l.1.trans s.property⟩,v,f,e,h⟩
  choose next hnext using step
  let seq := Nat.rec (motive:=fun _ => R) ⟨Round.init p,le_rfl⟩ next
  let s (n) := (seq n).val
  have steps (n) : Round.Next n (s n) (s (n+1)) := (hnext n (seq n)).1
  obtain ⟨U,c,hU,q,a,b⟩ := Round.fuse s steps
  choose f eq ok using fun n => (hnext n (seq n)).2
  refine ⟨q,b 0,⟨U,c,a,(fun x n => f n x),fun n => ⟨_,_,hU n,eq n⟩,?_⟩⟩
  intro n r l v hv
  apply cone_force
  intro t k
  have y := t.inside
  have u := y.mono (k.trans l)
  have w := ok n t.point (u.mono (b (n+1)))
  rw [show f n t.point = v from hv t.point (y.mono k)] at w
  exact ⟨_,narrow_le y (s n).K (s n).h,(cone_mono
    (narrow_mono ((k.trans l).trans (b (n+1))) (Close.refl _ _ _))).trans w⟩

abbrev RealRead (p : Cond I) (x : RealB (RO (Cond I))) :=
  Reading p (fun n b => lit (x n) b)

theorem real_read (p : Cond I) (x : RealB (RO (Cond I))) :
    ∃ q ≤ p, Nonempty (RealRead q x) := by
  apply reading
  intro n
  apply cone_force
  intro r _
  obtain ⟨q,l,v,b⟩ := cone_bit (x n) r
  exact ⟨q,l,le_iSup_of_le v b⟩

theorem Reading.eq_of (r : Reading p A) {x y : World I} (h : ∀ i ∈ r.S, x i = y i) :
    r.f x = r.f y := by
  funext n
  obtain ⟨K,m,g,t⟩ := r.dep n
  exact t x y fun i hi => by rw [h i (g hi)]; exact Agree.refl _ _

theorem Reading.force_bit {x : RealB (RO (Cond I))} (r : RealRead p x)
    (l : q ≤ p) (n : Nat) (b : Bool) :
    cone q ≤ lit (x n) b ↔ ∀ y, q.In y → r.f y n = b := by
  refine ⟨fun g y hy => ?_,r.sound n q l b⟩
  obtain ⟨K,k,_,a⟩ := r.dep n
  have t := narrow_le hy K k
  have v := r.sound n _ (t.trans l) (r.f y n) (fun z hz => (a y z (narrowed hz)).symm)
  exact unique_bit (cone_ne _) v ((cone_mono t).trans g)

theorem Reading.force_prefix {x : RealB (RO (Cond I))} (r : RealRead p x)
    (l : q ≤ p) {u : Bits} {k : Nat} :
    cone q ≤ matchW x (start u k) ↔ ∀ y, q.In y → Agree k (r.f y) u := by
  rw [match_start]
  exact ⟨fun g y h i hi => (r.force_bit l _ _).mp (g i hi) _ h,
    fun g i hi => (r.force_bit l _ _).mpr (fun y h => g y h i hi)⟩

end Cond
end Sacks
