import Sacks.Extension

/-! Coherent recursion along a tree of countable initial segments.
The order on the assigned points may itself be decided in stages. -/

set_option autoImplicit false
noncomputable section
namespace Sacks.Diagram

open Classical

variable {A : Set Bits} {R : Order} {X : Values}

theorem finite_character (h : ∀ x ∈ A, ∀ L : List Bits, (∀ y ∈ L, y ∈ A) →
    ∃ (D : Set Bits) (S : Order) (Y : Values), x ∈ D ∧ (∀ y ∈ L, y ∈ D) ∧
    Frozen D X Y ∧ (∀ a ∈ D, ∀ b ∈ D, S a b ↔ R a b) ∧ Good D S Y) :
    Good A R X := by
  constructor
  · intro x hx y hy r
    obtain ⟨D,S,Y,d,l,f,e,g⟩ := h x hx [y] (by simp [hy])
    have b := l y (List.mem_singleton_self _)
    rw [← f x d,← f y b]
    exact g.pos _ d _ b ((e _ d _ b).mpr r)
  · intro T u L l no x hx n
    obtain ⟨D,S,Y,d,v,f,e,g⟩ := h x hx L l
    have t : ¬Hit T L Y := by
      rintro ⟨j,hj⟩
      have eq : front L Y j = front L X j :=
        List.map_inj_left.mpr fun y hy => congrArg (fun z => start z j) (f y (v y hy))
      exact no ⟨j,eq ▸ hj⟩
    obtain ⟨Z,w,a,b⟩ := g.flex T u L v t x d n
    let W : Values := fun y => if y ∈ D then Z y else X y
    refine ⟨W,?_,by simpa [W,d,f x d] using a,fun y _ => ?_⟩
    · rintro ⟨j,hj⟩
      have eq : front L W j = front L Z j := by
        apply List.map_inj_left.mpr
        intro y hy
        simp [W,v y hy]
      exact w ⟨j,eq ▸ hj⟩
    · by_cases hy : y ∈ D
      · rw [show W y = Z y from if_pos hy,← f y hy,← e x d y hy]
        exact b y hy
      · rw [show W y = X y from if_neg hy]
        exact ⟨fun _ _ => rfl,fun _ => rfl⟩

structure Schedule (I : Type) [PartialOrder I] where
  wf : WellFounded (fun p q : I => q < p)
  chain : ∀ {p q r : I}, p ≤ q → p ≤ r → q ≤ r ∨ r ≤ q
  dom : I → Set Bits
  ct : ∀ p, (dom p).Countable
  R : I → Order
  laws : ∀ p, Laws (dom p) (R p)
  mono : ∀ {p q}, p ≤ q → dom q ⊆ dom p
  stable : ∀ {p q}, p ≤ q → ∀ x ∈ dom q, ∀ y ∈ dom q, R q x y ↔ R p x y
  down : ∀ {p q}, p ≤ q → ∀ x ∈ dom p, ∀ y ∈ dom q, R p x y → x ∈ dom q

namespace Schedule
variable {I : Type} [PartialOrder I] (S : Schedule I)

def old (p : I) : Set Bits := {x | ∃ q, p < q ∧ x ∈ S.dom q}

theorem old_sub (p : I) : S.old p ⊆ S.dom p := by
  rintro x ⟨q,h,a⟩
  exact S.mono h.le a

theorem together (p : I) (x) (hx : x ∈ S.old p) (L : List Bits)
    (hL : ∀ y ∈ L, y ∈ S.old p) :
    ∃ q, p < q ∧ x ∈ S.dom q ∧ ∀ y ∈ L, y ∈ S.dom q := by
  induction L with
  | nil =>
    obtain ⟨q,u,t⟩ := hx
    exact ⟨q,u,t,by simp⟩
  | cons a L ih =>
    obtain ⟨q,t,g,h⟩ := ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
    obtain ⟨r,v,b⟩ := hL a (List.mem_cons_self ..)
    rcases S.chain t.le v.le with l|l
    · exact ⟨q,t,g,List.forall_mem_cons.mpr ⟨S.mono l b,h⟩⟩
    · exact ⟨r,v,S.mono l g,List.forall_mem_cons.mpr ⟨b,fun y u => S.mono l (h y u)⟩⟩

def Solves (p : I) (X : Values) (F : (q : I) → p < q → Values) : Prop :=
  Good (S.dom p) (S.R p) X ∧ ∀ q (l : p < q), Frozen (S.dom q) (F q l) X

def chooseStep (p : I) (F : (q : I) → p < q → Values) : Values :=
  Classical.epsilon (fun X => S.Solves p X F)

def table : I → Values :=
  S.wf.fix (C:=fun _ => Values) S.chooseStep

theorem table_solves (p : I) : S.Solves p (S.table p) (fun q _ => S.table q) := by
  induction p using S.wf.induction with
  | h p ih =>
    have frozen (q r : I) (l : p < q) (g : q ≤ r) :
        Frozen (S.dom r) (S.table r) (S.table q) := by
      rcases g.eq_or_lt with e|e
      · subst r; exact fun _ _ => rfl
      · exact (ih q l).2 r e
    let X : Values := fun x => if h : x ∈ S.old p then
      S.table (Exists.choose (show ∃ q, p < q ∧ x ∈ S.dom q from h)) x
      else fun _ => false
    have keep (q : I) (l : p < q) : Frozen (S.dom q) X (S.table q) := by
      intro x hx
      have h : ∃ r, p < r ∧ x ∈ S.dom r := ⟨q,l,hx⟩
      unfold X
      rw [dif_pos (show x ∈ S.old p from h)]
      rcases S.chain l.le h.choose_spec.1.le with e|e
      · exact frozen _ _ l e _ h.choose_spec.2
      · exact (frozen _ _ h.choose_spec.1 e _ hx).symm
    have good : Good (S.old p) (S.R p) X := by
      apply finite_character
      intro x hx L hL
      obtain ⟨q,l,a,b⟩ := S.together p x hx L hL
      exact ⟨_,_,_,a,b,keep q l,S.stable l.le,(ih q l).1⟩
    have down : ∀ x ∈ S.dom p, ∀ y ∈ S.old p, S.R p x y → x ∈ S.old p := by
      rintro x hx y ⟨q,l,h⟩ r
      exact ⟨q,l,S.down l.le x hx y h r⟩
    obtain ⟨Y,t,g⟩ := extend (S.old_sub p) (S.ct p) (S.laws p) down good
    have eq : S.table p = S.chooseStep p (fun q _ => S.table q) :=
      S.wf.fix_eq (C:=fun _ => Values) S.chooseStep p
    rw [eq]
    apply Classical.epsilon_spec (p:=fun Z => S.Solves p Z (fun q _ => S.table q))
    exact ⟨Y,g,fun q l x hx => (t x ⟨q,l,hx⟩).trans (keep q l x hx).symm⟩

theorem coherent {p q : I} (l : p ≤ q) {x : Bits} (h : x ∈ S.dom q) :
    S.table p x = S.table q x := by
  rcases l.eq_or_lt with e|e
  · rw [e]
  · exact (S.table_solves p).2 q e x h

end Schedule
end Sacks.Diagram
