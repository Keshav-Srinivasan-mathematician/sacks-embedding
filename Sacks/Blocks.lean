import Sacks.Independent
import Sacks.Obstruction

/-! One block for each coordinate to recover. On a dense set we
choose either a constant list or a list which records the successive
bits of the omitted coordinate. Boolean mixing combines the choices. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Cardinal Classical

/-- Use as many coordinates as the successor of the ground continuum.
The countably many blocks and their extra default entries do not change
this cardinality. -/
abbrev Labels := (Order.succ continuum).ord.ToType
abbrev Idx := Nat × Option Labels

theorem many_labels : continuum < #Labels := by
  rw [Labels, mk_ord_toType]
  exact Order.lt_succ _

theorem index_size : #Idx = Order.succ continuum := by
  have i : ℵ₀ ≤ Order.succ continuum := count_cont.trans (Order.lt_succ _).le
  rw [Idx,mk_prod,lift_id,lift_id,mk_nat,mk_option,Labels,mk_ord_toType,add_eq_max i,
    max_eq_left (one_le_aleph0.trans i),mul_eq_max le_rfl i,max_eq_right i]

theorem index_size_of_CH (ch : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ_ 1) : #Idx = ℵ_ 2 := by
  rw [index_size,cont_eq,ch,succ_aleph,one_add_one_eq_two]

namespace Cond

theorem common_large {A I : Type} (m : continuum < #A) (s : A → Cond I) :
    ∃ (f : Nat → A), Function.Injective f ∧ ∃ q, ∀ n, q ≤ s (f n) := by
  obtain ⟨D,b,r,c,_,v⟩ := delta m (fun a => (s a).supp) (fun a => (s a).ct)
  have := c.to_subtype
  obtain ⟨U,a,h⟩ := thin b (fun j : D => fun i : r => s j i) (small_fun Tree.small)
  have := large_infinite a
  let e := Infinite.natEmbedding U
  let f (n : Nat) : D := (e n).val
  have inj : Function.Injective (fun n => (f n).val) :=
    fun _ _ g => e.injective (Subtype.ext (Subtype.ext g))
  have over (j k : Nat) (i) (u : i ∈ (s (f j)).supp) (w : i ∈ (s (f k)).supp) :
      s (f j) i = s (f k) i := by
    by_cases l : j = k
    · rw [l]
    have t : i ∈ r := v (f j).property (f k).property (fun g => l (inj g)) ⟨u,w⟩
    exact congrFun (h (f j) (e j).property (f k) (e k).property) ⟨i,t⟩
  obtain ⟨q,r,_,_⟩ := combine (s:=fun n => s (f n)) over
  exact ⟨_,inj,q,r⟩

end Cond
open Cond
namespace Blocks

abbrev C := BA Idx
abbrev Label := @Cond.coord Idx
abbrev Images := Idx → Name Idx

variable {p q : Cond Idx} {a b : C} {i : Idx} {X : Images}
variable {n : Nat} {s t : Series C}

def present (i : Idx) (s : Series C) : C := ⨆ m, (Label i ≈ᵣ s m)

def within (a : C) (n : Nat) (s : Series C) : Prop :=
  ∀ m, a ≤ ⨆ j, (s m ≈ᵣ Label (n,j))

def faithful (X : Images) (a : C) (n : Nat) (s : Series C) (u : Name Idx) : Prop :=
  ∀ j : Labels, ∀ b ≤ a, b ≤ (X (n,some j) ≤ᵀᵇ u) ↔ b ≤ present (n,some j) s

def defeats (X : Images) (a : C) (i : Idx) (n : Nat) (s : Series C) : Prop :=
  ∀ b ≤ a, b ≠ ⊥ → ∀ u, Omits i u → faithful X b n s u → False

theorem present_move (h : ∀ m, a ≤ (s m ≈ᵣ t m))
    (g : a ≤ present i s) : a ≤ present i t := by
  apply force_dense
  intro b l bn
  obtain ⟨m,r,k,rn,v⟩ := pickB bn (l.trans g)
  exact ⟨r,k,rn,le_iSup_of_le m (same_trans v ((k.trans l).trans (h m)))⟩

theorem single_defeats (i : Idx) (n : Nat) (j : Labels)
    (h : ∀ q ≤ p, ¬Local i (cone q) (X (n,some j))) :
    ∃ s, within (cone p) n s ∧ defeats X (cone p) i n s := by
  let s : Series C := fun _ => Label (n,some j)
  refine ⟨s,fun _ => le_iSup_of_le (some j) (same_refl _),?_⟩
  intro b l bn u g t
  have a := (t j b le_rfl).mpr (le_iSup_of_le 0 (same_refl _))
  obtain ⟨e,c,k,cn,w⟩ := pickB bn a
  obtain ⟨q,y,z⟩ := cone_refine cn (k.trans l)
  exact h _ y (local_computed (e:=e) g (z.trans w))

def toggle (a : C) (x y : Name Idx) : Name Idx :=
  fun k => (a ⊓ x k) ⊔ (aᶜ ⊓ y k)

theorem left_toggle (a : C) (x y : Name Idx) : a ≤ (toggle a x y ≈ᵣ x) := by
  apply same_iff.mpr
  intro k b l
  refine ⟨fun u => ?_,fun g => le_sup_of_le_left (le_inf l g)⟩
  apply force_dense
  intro r t rn
  obtain ⟨s,w,sn,v|v⟩ := splitB rn (t.trans u)
  · exact ⟨s,w,sn,v.trans inf_le_right⟩
  · exact (impossible sn ((w.trans t).trans l) (v.trans inf_le_left)).elim

theorem right_toggle (a : C) (x y : Name Idx) : aᶜ ≤ (toggle a x y ≈ᵣ y) := by
  have e : toggle a x y = toggle aᶜ y x := by funext k; simp [toggle,sup_comm]
  rw [e]; exact left_toggle .. 

def recordBits (i : Idx) (n : Nat) (f : Nat → Labels) : Series C :=
  fun k => toggle (Label i k) (Label (n,some (f k))) (Label (n,none))

theorem recorded (i : Idx) (n : Nat) {f : Nat → Labels} (h : Function.Injective f)
    (k : Nat) : present (n,some (f k)) (recordBits i n f) = Label i k := by
  apply le_antisymm
  · apply iSup_le
    intro m
    apply force_intro
    intro b l bn e
    obtain ⟨a,t,an,u|u⟩ := caseB (Label i m) bn
    · have w := same_trans (t.trans l) (u.trans (left_toggle _ _ _))
      have eq : k = m := by
        by_contra ne
        exact impossible an w (le_top.trans (coord_sep _ _ (fun g =>
          ne (h (Option.some.inj (congrArg Prod.snd g))))))
      subst m
      exact impossible an u (t.trans e)
    · have w := same_trans (t.trans l) (u.trans (right_toggle _ _ _))
      exact impossible an w (le_top.trans (coord_sep _ _ (by simp)))
  · exact le_iSup_of_le k (same_symm (left_toggle ..))

theorem record_within (i : Idx) (n : Nat) (f : Nat → Labels) (a : C) :
    within a n (recordBits i n f) := by
  intro m
  apply force_dense
  intro b _ bn
  obtain ⟨q,l,qn,h|h⟩ := caseB (Label i m) bn
  · exact ⟨q,l,qn,le_iSup_of_le (some (f m)) (h.trans (left_toggle ..))⟩
  · exact ⟨q,l,qn,le_iSup_of_le none (h.trans (right_toggle ..))⟩

theorem record_defeats (i : Idx) (n : Nat) {f : Nat → Labels} (inj : Function.Injective f)
    (h : ∀ k, Local i (cone p) (X (n,some (f k)))) :
    defeats X (cone p) i n (recordBits i n f) := by
  intro b l bn u g t
  obtain ⟨q,d⟩ := ro_dense bn
  choose v o z using h
  apply coord_not_local i q
  refine ⟨fun k => v k ≤ᵀᵇ u,fun k => (o k).red g,same_iff.mpr ?_⟩
  intro k c m
  have s := (m.trans d).trans (l.trans (z k))
  have a := t (f k) c (m.trans d)
  rw [recorded i n inj k] at a
  exact ⟨fun y => red_move (a.mpr y) s (same_refl _),
    fun y => a.mp (red_move y (same_symm s) (same_refl _))⟩

theorem dense (X : Images) (p : Cond Idx) (i : Idx) (n : Nat) :
    ∃ q ≤ p, ∃ s, within (cone q) n s ∧ defeats X (cone q) i n s := by
  by_cases h : ∀ j, ∃ q ≤ p, Local i (cone q) (X (n,some j))
  · choose r l g using h
    obtain ⟨f,inj,q,k⟩ := common_large many_labels r
    refine ⟨q,(k 0).trans (l _),_,record_within i n f _,record_defeats i n inj ?_⟩
    intro m
    obtain ⟨v,t,e⟩ := g (f m)
    exact ⟨v,t,(cone_mono (k m)).trans e⟩
  · push Not at h
    obtain ⟨j,f⟩ := h
    exact ⟨p,le_rfl,single_defeats i n j f⟩

theorem choose_block (X : Images) (p : Cond Idx) (i : Idx) (n : Nat) :
    ∃ s, within (cone p) n s ∧ defeats X (cone p) i n s := by
  obtain ⟨A,d,h,m⟩ := antichain (p:=cone p)
    (fun b => ∃ s, within b n s ∧ defeats X b i n s) (by
      intro a l an
      obtain ⟨r,_,t⟩ := cone_refine an l
      obtain ⟨q,k,w⟩ := dense X r i n
      exact ⟨_,(cone_mono k).trans t,cone_ne q,w⟩)
  choose f w v using fun a : A => (h a.val a.property).2.2
  let s : Series C := fun k => glue Subtype.val (fun a => f a k)
  have e (a : A) (k : Nat) : a.val ≤ (s k ≈ᵣ f a k) := mix_agrees d _ a
  refine ⟨s,?_,?_⟩
  · intro k
    refine m.trans (iSup_le fun a => ?_)
    apply force_dense
    intro b l bn
    obtain ⟨j,r,t,rn,g⟩ := pickB bn (l.trans (w a k))
    exact ⟨r,t,rn,le_iSup_of_le j (same_trans ((t.trans l).trans (e a k)) g)⟩
  · intro b l bn u g k
    obtain ⟨a,r,t,rn,z⟩ := pickB bn (l.trans m)
    apply v a r z rn u g
    intro j c y
    have eq (m) := (y.trans z).trans (e a m)
    exact (k j c (y.trans t)).trans ⟨present_move eq,
      present_move (fun m => same_symm (eq m))⟩

def merge (s : Nat → Series C) : Series C := fun k => s k.unpair.1 k.unpair.2

theorem merged {s : Nat → Series C} (h : ∀ j, within a j (s j)) (l : b ≤ a)
    (n : Nat) (j : Labels) :
    b ≤ present (n,some j) (merge s) ↔ b ≤ present (n,some j) (s n) := by
  constructor
  · intro g
    apply force_dense
    intro c k cn
    obtain ⟨m,r,t,rn,u⟩ := pickB cn (k.trans g)
    obtain ⟨v,z,w,zn,e⟩ := pickB rn (((t.trans k).trans l).trans (h m.unpair.1 m.unpair.2))
    have eq : n = m.unpair.1 := by
      by_contra ne
      exact impossible zn (same_trans (w.trans u) e)
        (le_top.trans (coord_sep _ _ (fun b => ne (congrArg Prod.fst b))))
    subst n
    exact ⟨r,t,rn,le_iSup_of_le m.unpair.2 u⟩
  · intro g
    refine g.trans (iSup_le fun m => le_iSup_of_le (Nat.pair n m) ?_)
    simp [merge]

theorem all_blocks (F : Pattern (cone p) Label) (S : Set Idx) (c : S.Countable) :
    ∃ s, ∀ i ∈ S, ∀ q ≤ p, ¬Local i (cone q) (F.b s) := by
  obtain ⟨a,e⟩ := (c.insert (0,none)).exists_eq_range ⟨_,Set.mem_insert ..⟩
  choose s w h using fun n => choose_block F.x p (a n) n
  refine ⟨merge s,fun i hi q l u => ?_⟩
  obtain ⟨n,rfl⟩ := Set.mem_range.mp (e ▸ Set.mem_insert_of_mem (0,none) hi :
    i ∈ Set.range a)
  obtain ⟨v,t,z⟩ := u
  apply h n _ (cone_mono l) (cone_ne q) v t
  intro j b k
  have d := k.trans (cone_mono l)
  have g := (F.trace b d (n,some j) (merge s)).trans (merged w d n j)
  exact ⟨fun y => g.mp (red_move y (same_refl _) (k.trans (same_symm z))),
    fun y => red_move (g.mpr y) (same_refl _) (k.trans z)⟩

end Blocks
end Sacks
