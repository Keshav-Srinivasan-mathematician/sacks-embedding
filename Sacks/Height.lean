import Sacks.Obstruction

/-!
# The obstruction has height exactly three

Height counts elements of a chain. The upper bound is a statement about
Boolean truth, so a chain cannot appear even below a smaller condition.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks

variable {B : Type} [CompleteBooleanAlgebra B] {p : B}

def strict (R : RelB B) (x y : RealB B) := R x y ⊓ (x ≈ᵣ y)ᶜ

def three (R : RelB B) : B :=
  ⨆ x, ⨆ y, ⨆ z, strict R x y ⊓ strict R y z

def four (R : RelB B) : B :=
  ⨆ x, ⨆ y, ⨆ z, ⨆ w, strict R x y ⊓ (strict R y z ⊓ strict R z w)

def heightThree (R : RelB B) := three R ⊓ (four R)ᶜ

namespace Obstruction

theorem strict_tag {x y : RealB B} {a b : Kind} (ne : a ≠ b)
    (g : Link p (tag a x) (tag b y)) : p ≤ strict (order B) (tag a x) (tag b y) :=
  le_inf (link_edge g) (notB_intro fun _ _ n h => ne (tag_eq n h))

theorem chain : (⊤ : B) ≤ three (order B) := by
  let z : RealB B := fun _ => ⊥
  let y := row z 0
  let x := row y 0
  exact le_iSup_of_le (tag low x) (le_iSup_of_le (tag mid y)
    (le_iSup_of_le (tag high z) (le_inf
      (strict_tag (by decide) (.lm y 0 (same_refl _) (same_refl _)))
      (strict_tag (by decide) (.mh z 0 (same_refl _) (same_refl _))))))

theorem no_four_links {x y z w : RealB B} (n : p ≠ ⊥)
    (a : Link p x y) (b : Link p y z) (c : Link p z w)
    (u : p ≤ (x ≈ᵣ y)ᶜ) (v : p ≤ (y ≈ᵣ z)ᶜ) (t : p ≤ (z ≈ᵣ w)ᶜ) : False := by
  cases a with
  | eq e => exact impossible n e u
  | mh _ _ _ e | lh _ _ _ _ e =>
    cases b with
    | eq d => exact impossible n d v
    | lm _ _ d _ | mh _ _ d _ | lh _ _ _ d _ => exact clash n e d (by decide)
  | lm _ _ _ e =>
    cases b with
    | eq d => exact impossible n d v
    | lm _ _ d _ | lh _ _ _ d _ => exact clash n e d (by decide)
    | mh _ _ _ k =>
      cases c with
      | eq d => exact impossible n d t
      | lm _ _ d _ | mh _ _ d _ | lh _ _ _ d _ => exact clash n k d (by decide)

theorem no_four : (⊤ : B) ≤ (four (order B))ᶜ := by
  apply notB_intro
  intro _ _ pn h
  obtain ⟨x,_,_,n,h⟩ := pickB pn h
  obtain ⟨y,_,_,n,h⟩ := pickB n h
  obtain ⟨z,_,_,n,h⟩ := pickB n h
  obtain ⟨w,p,_,n,h⟩ := pickB n h
  have a : p ≤ strict (order B) x y := h.trans inf_le_left
  have b : p ≤ strict (order B) y z := h.trans (inf_le_right.trans inf_le_left)
  have c : p ≤ strict (order B) z w := h.trans (inf_le_right.trans inf_le_right)
  obtain ⟨q,l,qn,r⟩ := link_some n (a.trans inf_le_left)
  obtain ⟨s,k,sn,u⟩ := link_some qn (l.trans (b.trans inf_le_left))
  obtain ⟨t,d,tn,v⟩ := link_some sn ((k.trans l).trans (c.trans inf_le_left))
  have m := d.trans (k.trans l)
  exact no_four_links tn (r.mono (d.trans k)) (u.mono d) v (m.trans (a.trans inf_le_right))
    (m.trans (b.trans inf_le_right)) (m.trans (c.trans inf_le_right))

theorem height : (⊤ : B) ≤ heightThree (order B) :=
  le_inf chain no_four

end Obstruction
end Sacks
