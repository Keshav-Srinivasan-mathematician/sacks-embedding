import Sacks.Statement
import Sacks.Joint

/-! A fixed height-three partial order on all binary sequences.
Two initial bits specify the level or the isolated part. A middle
point names its bottom predecessors by columns, and a top point
names its middle predecessors by its first thirteen columns. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
namespace Obstruction

variable {B : Type} [CompleteBooleanAlgebra B] {p q : B}
variable {x y z u v : RealB B}

abbrev Kind := Bool × Bool
def low : Kind := (false,false)
def mid : Kind := (false,true)
def high : Kind := (true,false)
def extra : Kind := (true,true)

def tag (k : Kind) (x : RealB B) : RealB B
  | 0 => if k.1 then ⊤ else ⊥
  | 1 => if k.2 then ⊤ else ⊥
  | n+2 => x n

def data (x : RealB B) : RealB B := fun n => x (n+2)

theorem tag_same (k : Kind) (a : p ≤ (x ≈ᵣ y)) : p ≤ (tag k x ≈ᵣ tag k y) := by
  apply same_iff.mpr
  rintro (_|_|n) r h
  · exact Iff.rfl
  · exact Iff.rfl
  · exact same_iff.mp a n r h

theorem tail_eq (a : p ≤ (x ≈ᵣ y)) : p ≤ (data x ≈ᵣ data y) :=
  same_iff.mpr (fun n => same_iff.mp a (n+2))

theorem tag_eq {i j : Kind} (n : p ≠ ⊥) (a : p ≤ (tag i x ≈ᵣ tag j y)) : i = j := by
  have bit (b : Bool) : p ≤ lit (if b then ⊤ else (⊥ : B)) b := by cases b <;> simp
  exact Prod.ext (unique_bit n ((bit_same a 0 i.1).mp (bit _)) (bit _))
    (unique_bit n ((bit_same a 1 i.2).mp (bit _)) (bit _))

theorem clash {i j : Kind} (n : p ≠ ⊥) (a : p ≤ (z ≈ᵣ tag i x))
    (b : p ≤ (z ≈ᵣ tag j y)) (d : i ≠ j) : False :=
  d (tag_eq n (same_trans (same_symm a) b))

inductive Link (p : B) (x y : RealB B) : Prop
  | eq : p ≤ (x ≈ᵣ y) → Link p x y
  | lm (s : RealB B) (i : Nat) :
      p ≤ (x ≈ᵣ tag low (row s i)) → p ≤ (y ≈ᵣ tag mid s) → Link p x y
  | mh (s : RealB B) (j : Fin 13) :
      p ≤ (x ≈ᵣ tag mid (row s j)) → p ≤ (y ≈ᵣ tag high s) → Link p x y
  | lh (s : RealB B) (j : Fin 13) (i : Nat) :
      p ≤ (x ≈ᵣ tag low (row (row s j) i)) → p ≤ (y ≈ᵣ tag high s) → Link p x y

namespace Link

theorem mono (h : Link p x y) (l : q ≤ p) : Link q x y := by
  cases h with
  | eq a => exact .eq (l.trans a)
  | lm _ _ a b => exact .lm _ _ (l.trans a) (l.trans b)
  | mh _ _ a b => exact .mh _ _ (l.trans a) (l.trans b)
  | lh _ _ _ a b => exact .lh _ _ _ (l.trans a) (l.trans b)

theorem move (h : Link p x y) (a : p ≤ (u ≈ᵣ x)) (b : p ≤ (v ≈ᵣ y)) :
    Link p u v := by
  cases h with
  | eq e => exact .eq (same_trans (same_trans a e) (same_symm b))
  | lm _ _ t g => exact .lm _ _ (same_trans a t) (same_trans b g)
  | mh _ _ t g => exact .mh _ _ (same_trans a t) (same_trans b g)
  | lh _ _ _ t g => exact .lh _ _ _ (same_trans a t) (same_trans b g)

theorem trans (n : p ≠ ⊥) (a : Link p x y) (b : Link p y z) : Link p x z := by
  cases a with
  | eq e => exact b.move e (same_refl _)
  | lm s i h e =>
    cases b with
    | eq t => exact (.lm s i h e : Link p x y).move (same_refl _) (same_symm t)
    | mh r j t w =>
      have u : p ≤ (s ≈ᵣ row r j) := tail_eq (same_trans (same_symm e) t)
      exact .lh r j i (same_trans h (tag_same _ (row_same u i))) w
    | lm _ _ t _ | lh _ _ _ t _ => exact (clash n e t (by decide)).elim
  | mh s i h e =>
    cases b with
    | eq t => exact (.mh s i h e : Link p x y).move (same_refl _) (same_symm t)
    | lm _ _ t _ | lh _ _ _ t _ | mh _ _ t _ => exact (clash n e t (by decide)).elim
  | lh s j i h e =>
    cases b with
    | eq t => exact (.lh s j i h e : Link p x y).move (same_refl _) (same_symm t)
    | lm _ _ t _ | lh _ _ _ t _ | mh _ _ t _ => exact (clash n e t (by decide)).elim

theorem anti (n : p ≠ ⊥) (a : Link p x y) (b : Link p y x) : p ≤ (x ≈ᵣ y) := by
  cases a with
  | eq e => exact e
  | lm _ _ h e | mh _ _ h e | lh _ _ _ h e =>
    cases b with
    | eq t => exact same_symm t
    | lm _ _ t w | mh _ _ t w | lh _ _ _ t w =>
      first | exact (clash n e t (by decide)).elim | exact (clash n h w (by decide)).elim
end Link

def edge (x y : RealB B) : B := ⨆ b, ⨆ (_ : Link b x y), b

theorem link_edge (h : Link p x y) : p ≤ edge x y :=
  le_iSup_of_le p (le_iSup_of_le h le_rfl)

theorem link_some (pn : p ≠ ⊥) (a : p ≤ edge x y) : ∃ q ≤ p, q ≠ ⊥ ∧ Link q x y := by
  obtain ⟨b,r,l,rn,u⟩ := pickB pn a
  obtain ⟨h,q,k,qn,t⟩ := pickB rn u
  exact ⟨q,k.trans l,qn,h.mono t⟩

def order (B : Type) [CompleteBooleanAlgebra B] : RelB B where
  val := edge
  move := by
    intro p x y u v a b h
    apply force_dense
    intro q l qn
    obtain ⟨r,k,rn,w⟩ := link_some qn (l.trans h)
    exact ⟨r,k,rn,link_edge (w.move ((k.trans l).trans (same_symm a))
      ((k.trans l).trans (same_symm b)))⟩

theorem order_ok : (⊤ : B) ≤ isOrder (order B) := by
  refine le_inf (le_inf (le_iInf fun x => link_edge (.eq (same_refl _)))
    (le_iInf fun x => le_iInf fun y => imp_intro fun p _ _ h => ?_))
    (le_iInf fun x => le_iInf fun y => le_iInf fun z => imp_intro fun p _ _ h => ?_)
  · apply force_dense
    intro q l qn
    obtain ⟨r,k,rn,a⟩ := link_some qn (l.trans (h.trans inf_le_left))
    obtain ⟨s,t,sn,b⟩ := link_some rn ((k.trans l).trans (h.trans inf_le_right))
    exact ⟨s,t.trans k,sn,Link.anti sn (a.mono t) b⟩
  · apply force_dense
    intro q l qn
    obtain ⟨r,k,rn,a⟩ := link_some qn (l.trans (h.trans inf_le_left))
    obtain ⟨s,t,sn,b⟩ := link_some rn ((k.trans l).trans (h.trans inf_le_right))
    exact ⟨s,t.trans k,sn,link_edge (Link.trans sn (a.mono t) b)⟩

abbrev Below := Unit ⊕ Nat ⊕ Nat ⊕ Nat × Nat

def below (y : RealB B) : Below → RealB B
  | .inl _ => y
  | .inr (.inl i) => tag low (row (data y) i)
  | .inr (.inr (.inl j)) => tag mid (row (data y) j)
  | .inr (.inr (.inr (j,i))) => tag low (row (row (data y) j) i)

theorem bound (h : Link p x y) : ∃ i, p ≤ (x ≈ᵣ below y i) := by
  cases h with
  | eq a => exact ⟨.inl (),a⟩
  | lm s i a b =>
    have e : p ≤ (s ≈ᵣ data y) := tail_eq (same_symm b)
    exact ⟨.inr (.inl i),same_trans a (tag_same _ (row_same e i))⟩
  | mh s j a b =>
    have e : p ≤ (s ≈ᵣ data y) := tail_eq (same_symm b)
    exact ⟨.inr (.inr (.inl j)),same_trans a (tag_same _ (row_same e j))⟩
  | lh s j i a b =>
    have e : p ≤ (s ≈ᵣ data y) := tail_eq (same_symm b)
    exact ⟨.inr (.inr (.inr (j,i))),same_trans a (tag_same _ (row_same (row_same e j) i))⟩

theorem local_ok : (⊤ : B) ≤ locallyCountable (order B) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat Below
  refine le_iInf fun y => le_iSup_of_le (pack (fun n => below y (a n)))
    (le_iInf fun x => imp_intro fun p _ _ h => ?_)
  apply force_dense
  intro q l qn
  obtain ⟨r,t,rn,b⟩ := link_some qn (l.trans h)
  obtain ⟨i,e⟩ := bound b
  obtain ⟨n,rfl⟩ := ha i
  exact ⟨r,t,rn,le_iSup_of_le n (by rw [row_pack]; exact e)⟩

theorem low_low (h : p ≤ edge (tag low x) (tag low y)) :
    p ≤ (x ≈ᵣ y) := by
  apply force_dense
  intro q l qn
  obtain ⟨r,k,rn,w⟩ := link_some qn (l.trans h)
  cases w with
  | eq a => exact ⟨_,k,rn,tail_eq a⟩
  | lm _ _ _ e | mh _ _ _ e | lh _ _ _ _ e => exact (show low ≠ _ from by decide) (tag_eq rn e) |>.elim

theorem isolated (pn : p ≠ ⊥) (h : p ≤ edge (tag extra x) (tag high y)) : False := by
  obtain ⟨r,k,rn,w⟩ := link_some pn h
  cases w with
  | eq a | lm _ _ a _ | mh _ _ a _ | lh _ _ _ a _ =>
    have e := tag_eq rn a
    revert e
    decide

theorem bottom_middle (x : RealB B) (s : Nat → RealB B) :
    p ≤ edge (tag low x) (tag mid (pack s)) ↔ p ≤ ⨆ i, (x ≈ᵣ s i) := by
  constructor
  · intro h
    apply force_dense
    intro q l qn
    obtain ⟨r,k,rn,w⟩ := link_some qn (l.trans h)
    cases w with
    | eq a | mh _ _ a _ =>
      have e := tag_eq rn a
      exfalso; revert e; decide
    | lh _ _ _ _ b =>
      have e := tag_eq rn b
      exfalso; revert e; decide
    | lm z i a b =>
      have u : r ≤ (x ≈ᵣ row z i) := tail_eq a
      have t : r ≤ (pack s ≈ᵣ z) := tail_eq b
      have v := same_trans u (row_same (same_symm t) i)
      rw [row_pack] at v
      exact ⟨r,k,rn,le_iSup_of_le i v⟩
  · intro h
    apply force_dense
    intro q l qn
    obtain ⟨i,r,t,rn,e⟩ := pickB qn (l.trans h)
    exact ⟨r,t,rn,link_edge (.lm (pack s) i (tag_same _ (by rwa [row_pack])) (same_refl _))⟩

end Obstruction

abbrev Series (B : Type) := Nat → RealB B

variable {B I : Type} [CompleteBooleanAlgebra B] {p q : B} {g : I → RealB B}

/-- The exact trace property by itself, with no upper bounds or isolation
hypothesis. This is the input to the finite-join theorem. -/
structure Pattern (p : B) (g : I → RealB B) where
  x : I → RealB B
  b : Series B → RealB B
  distinct : ∀ i j, i ≠ j → p ≤ (x i ≈ᵣ x j)ᶜ
  trace : ∀ (q : B), q ≤ p → ∀ i s, q ≤ (x i ≤ᵀᵇ b s) ↔ q ≤ ⨆ n, (g i ≈ᵣ s n)

/-- What the top level and isolated point supply in a putative embedding. -/
def Pattern.Avoids (F : Pattern p g) (z : RealB B) : Prop :=
  ∀ s : Fin 13 → Series B, ∃ t, (∀ j, p ≤ (F.b (s j) ≤ᵀᵇ t)) ∧ p ≤ (z ≤ᵀᵇ t)ᶜ

def repeat13 {A : Type} (s : Fin 13 → A) (n : Nat) : A := s ⟨n % 13, Nat.mod_lt _ (by decide)⟩

@[simp] theorem repeat13_at {A : Type} (s : Fin 13 → A) (i : Fin 13) :
    repeat13 s i.val = s i := by
  simp [repeat13,Nat.mod_eq_of_lt i.isLt]

open Obstruction

theorem pattern_of (sep : ∀ i j, i ≠ j → p ≤ (g i ≈ᵣ g j)ᶜ)
    (F : Embedding p (order B)) : ∃ D : Pattern p g, ∃ z, D.Avoids z := by
  let star := tag extra (fun _ => (⊥ : B))
  refine ⟨⟨fun i => F.f (tag low (g i)),fun s => F.f (tag mid (pack s)),?_,?_⟩,F.f star,?_⟩
  · intro i j e
    apply notB_intro
    intro q l n h
    have r := (F.compare l (tag low (g i)) (tag low (g i))).mp
      (link_edge (.eq (same_refl _)))
    have w := (F.compare l (tag low (g i)) (tag low (g j))).mpr (red_move r (same_refl _) h)
    exact impossible n (low_low w) (l.trans (sep i j e))
  · intro q l i s
    exact (F.compare l _ _).symm.trans (bottom_middle _ _)
  · intro s
    let topData := pack (fun n => pack (repeat13 s n))
    refine ⟨F.f (tag high topData),fun i => (F.compare le_rfl _ _).mp
      (link_edge (.mh topData i ?_ (same_refl _))),notB_intro ?_⟩
    · simp only [topData,row_pack,repeat13_at]
      exact same_refl _
    · intro q l n h
      exact isolated n ((F.compare l _ _).mpr h)

namespace Pattern

variable (F : Pattern p g)

def restrict (l : q ≤ p) : Pattern q g where
  x := F.x
  b := F.b
  distinct i j e := l.trans (F.distinct i j e)
  trace _ k := F.trace _ (k.trans l)

theorem entry (s : Series B) (i : I) (n : Nat) (e : s n = g i) :
    p ≤ (F.x i ≤ᵀᵇ F.b s) := by
  apply (F.trace p le_rfl _ _).mpr
  exact le_iSup_of_le n (by rw [e]; exact same_refl _)

end Pattern
end Sacks
