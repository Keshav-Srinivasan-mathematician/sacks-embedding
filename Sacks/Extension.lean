import Sacks.Diagram

/-! Countable extensions of countable downward closed suborders.

Our invariant says a failed test on a finite tuple continues to fail
under some perturbation of a designated real, fixing every real outside
its upper cone and keeping a prescribed initial segment everywhere.
This implication has finite support, so it passes to increasing unions. -/

set_option autoImplicit false
noncomputable section
namespace Sacks

theorem denseChain {C I : Type} [Preorder C] [Countable I] (p : C) (task : I → C → Prop)
    (d : ∀ i q, ∃ r ≤ q, task i r) :
    ∃ f : Nat → C, f 0 = p ∧ Antitone f ∧ ∀ i, ∃ n, task i (f n) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat (Option I)
  have step (n : Nat) (q : C) : ∃ r ≤ q, ∀ i, a n = some i → task i r := by
    cases a n with
    | none => exact ⟨q,le_rfl,by simp⟩
    | some i =>
      obtain ⟨r,l,h⟩ := d i q
      exact ⟨r,l,by simpa⟩
  choose next hnext using step
  let f (n : Nat) := Nat.rec (motive:=fun _ => C) p next n
  refine ⟨f,rfl,antitone_nat_of_succ_le (fun n => (hnext n (f n)).1),fun i => ?_⟩
  obtain ⟨n,h⟩ := ha (some i)
  exact ⟨n+1,(hnext n (f n)).2 i h⟩

namespace Diagram

open Classical

variable {A B : Set Bits} {R : Order} {X Y : Values}

def Flexible (A : Set Bits) (R : Order) (Y : Values) : Prop :=
  ∀ (T : Test), T ∈ tests → ∀ L, (∀ y ∈ L, y ∈ A) → ¬Hit T L Y →
  ∀ x ∈ A, ∀ n : Nat, ∃ Z : Values, ¬Hit T L Z ∧ Z x ≠ Y x ∧
    ∀ y ∈ A, Agree n (Z y) (Y y) ∧ (¬R x y → Z y = Y y)

structure Good (A : Set Bits) (R : Order) (Y : Values) : Prop where
  pos : ∀ x ∈ A, ∀ y ∈ A, R x y → TR (Y x) (Y y)
  flex : Flexible A R Y

theorem Good.compare (g : Good A R Y) {x y : Bits} (hx : x ∈ A) (hy : y ∈ A) :
    R x y ↔ TR (Y x) (Y y) := by
  refine ⟨g.pos x hx y hy,?_⟩
  rintro ⟨e,he⟩
  by_contra no
  have h : ¬Hit (bad e) [x,y] Y := by
    rw [bad_iff]
    rintro ⟨n,b,m,k,t,v⟩
    exact v ((he n b).mp ⟨m,k,t⟩)
  obtain ⟨Z,nh,u,r⟩ := g.flex _ (bad_test e) [x,y] (by simp [hx,hy]) h x hx 0
  apply u
  funext n
  by_contra ne
  obtain ⟨m,k,t⟩ := (he n _).mpr rfl
  exact nh (bad_iff.mpr ⟨n,_,m,k,by rwa [(r y hy).2 no],ne⟩)

theorem good_empty (R : Order) (Y : Values) : Good ∅ R Y :=
  ⟨by simp,by simp [Flexible]⟩

structure Stage (A B : Set Bits) (R : Order) (X : Values) where
  D : Wires Bits
  f : Functional D
  legal : ∀ x i y, (x,i,y) ∈ D → x ∈ B ∧ x ∉ A ∧ y ∈ B ∧ R y x
  K : List Bits
  Ksub : ∀ x ∈ K, x ∈ B
  k : Nat
  Y : Values
  fix : Frozen A X Y
  ok : Fits D Y

namespace Stage

def accepts (p : Stage A B R X) (Z : Values) : Prop :=
  Frozen A X Z ∧ Fits p.D Z ∧ front p.K Z p.k = front p.K p.Y p.k

theorem self (p : Stage A B R X) : p.accepts p.Y := ⟨p.fix,p.ok,rfl⟩

instance : Preorder (Stage A B R X) where
  le q p := p.D ⊆ q.D ∧ ∀ Z, q.accepts Z → p.accepts Z
  le_refl _ := ⟨Finset.Subset.refl _,fun _ => id⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,fun Z t => g.2 Z (h.2 Z t)⟩

def initial (A B : Set Bits) (R : Order) (X : Values) : Stage A B R X where
  D := ∅
  f := by simp [Functional]
  legal := by simp
  K := []
  Ksub := by simp
  k := 0
  Y := X
  fix := fun _ _ => rfl
  ok := by simp [Fits]

variable (p : Stage A B R X)

theorem lock (L : List Bits) (h : ∀ x ∈ L, x ∈ B) (m : Nat) (Z : Values)
    (z : p.accepts Z) : ∃ q ≤ p, ∀ W, q.accepts W → front L W m = front L Z m := by
  let q : Stage A B R X := { p with
    K := p.K ++ L
    Ksub := fun x hx => (List.mem_append.mp hx).elim (p.Ksub x) (h x)
    k := max p.k m
    Y := Z
    fix := z.1
    ok := z.2.1 }
  refine ⟨q,⟨Finset.Subset.refl _,fun W w => ⟨w.1,w.2.1,?_⟩⟩,fun W w => ?_⟩
  · refine Eq.trans ?_ z.2.2
    exact front_iff.mpr (fun x hx =>
      (front_iff.mp w.2.2 x (List.mem_append_left _ hx)).down (le_max_left ..))
  · exact front_iff.mpr (fun x hx =>
      (front_iff.mp w.2.2 x (List.mem_append_right _ hx)).down (le_max_right ..))

theorem wire (x y : Bits) (hx : x ∈ B) (hy : y ∈ B) (ha : y ∉ A) (r : R x y) :
    ∃ q ≤ p, ∃ i, (y,i,x) ∈ q.D := by
  obtain ⟨m,hm⟩ := (p.D.image fun t => t.2.1).exists_nat_subset_range
  let i := max m p.k
  let D := insert (y,i,x) p.D
  have fresh (z : Bits) : (y,i,z) ∉ p.D := by
    intro h
    exact (Nat.not_lt_of_ge (le_max_left ..))
      (Finset.mem_range.mp (hm (Finset.mem_image.mpr ⟨_,h,rfl⟩)))
  have f : Functional D := by
    intro a j b c h g
    rcases Finset.mem_insert.mp h with e|e
    · cases e
      rcases Finset.mem_insert.mp g with l|l
      · cases l; rfl
      · exact (fresh _ l).elim
    · rcases Finset.mem_insert.mp g with l|l
      · cases l; exact (fresh _ e).elim
      · exact p.f _ _ _ _ e l
  have legal : ∀ a j b, (a,j,b) ∈ D → a ∈ B ∧ a ∉ A ∧ b ∈ B ∧ R b a := by
    intro a j b h
    rcases Finset.mem_insert.mp h with l|l
    · cases l; exact ⟨hy,ha,hx,r⟩
    · exact p.legal _ _ _ l
  have fix : Frozen A X (solve D p.Y) := by
    intro a ha
    rw [solve_unwired (fun j b h => (legal a j b h).2.1 ha),p.fix a ha]
  have locks : front p.K (solve D p.Y) p.k = front p.K p.Y p.k := by
    apply front_iff.mpr
    intro a _ n hn
    refine unchanged (Y:=p.Y) (fun _ n => n < p.k) (fun _ _ _ => rfl) ?_ a n hn
    intro b j c h t l
    rcases Finset.mem_insert.mp h with e|e
    · cases e
      exact ((Nat.not_lt_of_ge ((le_max_right m p.k).trans (le_col i t))) l).elim
    · exact ⟨lt_trans (lt_col ..) l,p.ok _ _ _ e t⟩
  let q : Stage A B R X := { p with
    D := D
    f := f
    legal := legal
    Y := solve D p.Y
    fix := fix
    ok := solves f p.Y }
  refine ⟨q,⟨Finset.subset_insert ..,?_⟩,i,Finset.mem_insert_self ..⟩
  intro Z h
  exact ⟨h.1,fun a j b e => h.2.1 _ j _ (Finset.mem_insert_of_mem e), h.2.2.trans locks⟩

theorem decideTest (L : List Bits) (h : ∀ x ∈ L, x ∈ B) (T : Test) :
    ∃ q ≤ p, ∀ Z, q.accepts Z → ∀ W, q.accepts W → Hit T L Z → Hit T L W := by
  by_cases a : ∃ Z, p.accepts Z ∧ Hit T L Z
  · obtain ⟨Z,z,m,t⟩ := a
    obtain ⟨q,l,g⟩ := p.lock L h m _ z
    exact ⟨q,l,fun _ _ W w _ => ⟨m,by rwa [g W w]⟩⟩
  · exact ⟨p,le_rfl,fun Z z _ _ g => (a ⟨Z,z,g⟩).elim⟩

abbrev Request (B : Set Bits) := (B × B) ⊕ (B × Nat) ⊕ (tests × List B)

def met : Request B → Prop
  | .inl (x,y) => y.val ∉ A → R x y → ∃ i, (y.val,i,x.val) ∈ p.D
  | .inr (.inl (x,n)) => ∀ Z, p.accepts Z → Z x n = p.Y x n
  | .inr (.inr (T,L)) => ∀ Z, p.accepts Z → ∀ W, p.accepts W →
      Hit T.val (L.map Subtype.val) Z → Hit T.val (L.map Subtype.val) W

theorem meetRequest (i : Request B) : ∃ q ≤ p, q.met i := by
  rcases i with ⟨x,y⟩ | ⟨x,n⟩ | ⟨T,L⟩
  · by_cases h : y.val ∉ A ∧ R x y
    · obtain ⟨q,l,t⟩ := p.wire _ _ x.property y.property h.1 h.2
      exact ⟨q,l,fun _ _ => t⟩
    · exact ⟨p,le_rfl,fun v u => (h ⟨v,u⟩).elim⟩
  · obtain ⟨q,l,t⟩ := p.lock [x.val] (by simp [x.property]) (n+1) _ p.self
    exact ⟨q,l,fun Z z => front_iff.mp ((t Z z).trans (t _ q.self).symm)
      _ (List.mem_singleton_self _) _ (Nat.lt_succ_self n)⟩
  · exact p.decideTest _ (fun _ h => by
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h; exact x.property) _

theorem common (sub : A ⊆ B) (s : Nat → Stage A B R X) (l : Antitone s)
    (metAll : ∀ i, ∃ n, (s n).met i) :
    ∃ Y, ∀ n, (s n).accepts Y := by
  have stab (x : Bits) (i : Nat) : ∃ b, ∀ m, ∃ n ≥ m, (s n).Y x i = b := by
    by_cases h : ∃ m, ∀ n ≥ m, (s n).Y x i = true
    · obtain ⟨m,h⟩ := h
      exact ⟨true,fun k => ⟨max m k,le_max_right ..,h _ (le_max_left ..)⟩⟩
    · push Not at h
      exact ⟨false,fun m => by
        obtain ⟨n,l,g⟩ := h m; exact ⟨n,l,Bool.eq_false_iff.mpr g⟩⟩
  choose Y hY using stab
  have eventual (x : Bits) (hx : x ∈ B) (i : Nat) :
      ∃ m, ∀ n ≥ m, (s n).Y x i = Y x i := by
    obtain ⟨m,hm⟩ := metAll (.inr (.inl (⟨x,hx⟩,i)))
    obtain ⟨k,hk,e⟩ := hY x i m
    have H (n) (hn : m ≤ n) : (s n).Y x i = (s m).Y x i :=
      hm _ ((l hn).2 _ (s n).self)
    exact ⟨m,fun n hn => (H n hn).trans ((H k hk).symm.trans e)⟩
  refine ⟨Y,fun n => ⟨?_,?_,?_⟩⟩
  · intro x hx
    funext i
    obtain ⟨m,h⟩ := eventual x (sub hx) i
    rw [← h m le_rfl,(s m).fix x hx]
  · intro x i y h k
    obtain ⟨hx,_,hy,_⟩ := (s n).legal x i y h
    obtain ⟨a,ha⟩ := eventual x hx (col i k)
    obtain ⟨b,hb⟩ := eventual y hy k
    let m := max n (max a b)
    rw [← ha m (by unfold m; omega),← hb m (by unfold m; omega)]
    exact (s m).ok _ _ _ ((l (le_max_left ..)).1 h) k
  · apply front_iff.mpr
    intro x hx i hi
    obtain ⟨m,lm,e⟩ := hY x i n
    rw [← e]
    exact front_iff.mp ((l lm).2 _ (s m).self).2.2 x hx i hi

end Stage

def Laws (B : Set Bits) (R : Order) : Prop :=
  (∀ x ∈ B, R x x) ∧
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, R x y → R y z → R x z)

theorem perturb (g : Flexible A R X) (law : Laws B R) (p : Stage A B R X)
    (a : p.accepts Y) {T : Test} (hT : T ∈ tests) (L : List Bits)
    (no : ∀ W, p.accepts W → ¬Hit T L W) (x : Bits) (hx : x ∈ B) (n : Nat) :
    ∃ Z : Values, ¬Hit T L Z ∧ Z x ≠ Y x ∧
      ∀ y ∈ B, Agree n (Z y) (Y y) ∧ (¬R x y → Z y = Y y) := by
  obtain ⟨O,V,old,hV,proj⟩ := projection A p.f (fun _ _ _ h => (p.legal _ _ _ h).2.1)
    p.K p.k p.Y L hT
  have v : ¬Hit V O X := by
    intro h
    obtain ⟨Z,f,u,l,w⟩ := (proj X).mp h
    exact no Z ⟨f,u,l⟩ w
  let m := max n p.k
  have tweak : ∃ W, ¬Hit V O W ∧ (x ∈ A → W x ≠ X x) ∧
      ∀ y ∈ A, Agree m (W y) (X y) ∧ (¬R x y → W y = X y) := by
    by_cases h : x ∈ A
    · obtain ⟨W,u,t,r⟩ := g V hV O old v x h m
      exact ⟨W,u,fun _ => t,r⟩
    · exact ⟨X,v,fun t => (h t).elim,fun _ _ => ⟨fun _ _ => rfl,fun _ => rfl⟩⟩
  obtain ⟨W,u,t,r⟩ := tweak
  let F : Values := fun y k => if y ∈ A then W y k else
    if y = x ∧ k = free m then !(Y y k) else Y y k
  let Z := solve p.D F
  have keep (y) (hy : y ∈ A) : Z y = W y := by
    unfold Z
    rw [solve_unwired (fun i z e => (p.legal y i z e).2.1 hy)]
    funext k; simp [F,hy]
  have small (y) : Agree m (Z y) (Y y) := by
    intro i hi
    refine unchanged (Y:=Y) (fun _ i => i < m) ?_ ?_ y i hi
    · intro y j hj
      by_cases hy : y ∈ A
      · simp only [F,if_pos hy,a.1 y hy]
        exact (r y hy).1 j hj
      · have jne : j ≠ free m :=
          ne_of_lt (lt_trans hj (Nat.lt_succ_of_le (Nat.right_le_pair ..)))
        simp [F,hy,jne]
    · exact fun y j z h k l => ⟨lt_trans (lt_col ..) l,a.2.1 _ _ _ h k⟩
  refine ⟨Z,?_,?_,fun y hy => ⟨(small y).down (le_max_left ..),fun h => ?_⟩⟩
  · intro hit
    exact u ((proj W).mpr ⟨Z,keep,solves p.f F,
      (front_iff.mpr fun y _ => (small y).down (le_max_right ..)).trans a.2.2,hit⟩)
  · by_cases h : x ∈ A
    · rw [keep x h,a.1 x h]
      exact t h
    · intro e
      have j := congrFun e (free m)
      unfold Z at j
      rw [solve_free] at j
      simp [F,h] at j
  · funext i
    refine unchanged (Y:=Y) (fun z _ => z ∈ B ∧ ¬R x z) ?_ ?_ y i ⟨hy,h⟩
    · intro z k l
      by_cases zA : z ∈ A
      · simp [F,zA,(r z zA).2 l.2,a.1 z zA]
      · have ne : z ≠ x := fun e => l.2 (e.symm ▸ law.1 x hx)
        simp [F,zA,ne]
    · intro z j b hj k l
      obtain ⟨hz,_,hb,le⟩ := p.legal _ _ _ hj
      exact ⟨⟨hb,fun e => l.2 (law.2 x hx b hb z hz e le)⟩,a.2.1 _ _ _ hj k⟩

theorem lift_list {L : List Bits} (h : ∀ x ∈ L, x ∈ B) :
    ∃ l : List B, l.map Subtype.val = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨u,e⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨⟨x,h x (List.mem_cons_self ..)⟩ :: u,by simp [e]⟩

theorem extend (sub : A ⊆ B) (c : B.Countable) (law : Laws B R)
    (down : ∀ x ∈ B, ∀ y ∈ A, R x y → x ∈ A) (g : Good A R X) :
    ∃ Y : Values, Frozen A X Y ∧ Good B R Y := by
  have := c.to_subtype
  have := tests_countable.to_subtype
  obtain ⟨s,_,l,met⟩ := denseChain (Stage.initial A B R X)
    (fun i p => p.met i) (fun i p => p.meetRequest i)
  obtain ⟨Y,hY⟩ := Stage.common sub s l met
  have fix := (hY 0).1
  refine ⟨Y,fix,?_,?_⟩
  · intro x hx y hy r
    by_cases ya : y ∈ A
    · have xa := down x hx y ya r
      rw [fix x xa,fix y ya]
      exact g.pos _ xa _ ya r
    obtain ⟨n,t⟩ := met (.inl (⟨x,hx⟩,⟨y,hy⟩))
    obtain ⟨i,e⟩ := t ya r
    exact col_TR ((hY n).2.1 y i x e)
  · intro T hT L gL no x hx k
    obtain ⟨U,rfl⟩ := lift_list gL
    obtain ⟨n,t⟩ := met (.inr (.inr (⟨T,hT⟩,U)))
    exact perturb g.flex law (s n) (hY n) hT _ (fun W w hit =>
      no (t W w Y (hY n) hit)) x hx k

end Diagram
end Sacks
