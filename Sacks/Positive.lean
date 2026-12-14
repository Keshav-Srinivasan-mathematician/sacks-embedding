import Sacks.Schedule
import Sacks.Collapse
import Sacks.Formal

/-! The positive Boolean model. On each branch of the collapse tree, the
settled parts form increasing downward closed suborders. -/

set_option autoImplicit false
noncomputable section
namespace Sacks.Collapse

variable (R : RelB B)

def schedule : Diagram.Schedule Node where
  wf := Node.founded
  chain := Node.chain
  dom := domain R
  ct := dom_count R
  R := rel R
  laws := laws R
  mono := monotone
  stable l _ _ _ h := ⟨rel_mono l,reflect l (of_dom h).2⟩
  down l _ _ _ h := downward l h

abbrev Index := Σ p, domain R p

def weight (x : RealB B) (i : Index R) : B :=
  cone i.1 ⊓ (x ≈ᵣ fixed i.2.val)

def output (i : Index R) : RealB B := fixed ((schedule R).table i.1 i.2)

def value (x : RealB B) : RealB B := glue (weight R x) (output R)

theorem value_at {x : RealB B} {p : Node} {y : Bits}
    (a : cone p ≤ (x ≈ᵣ fixed y)) (g : y ∈ domain R p) :
    cone p ≤ (value R x ≈ᵣ fixed ((schedule R).table p y)) := by
  have h : cone p ≤ weight R x ⟨p,y,g⟩ := le_inf le_rfl a
  refine h.trans (glue_agrees (output R) ?_ ⟨p,y,g⟩)
  rintro ⟨q,u,e⟩ ⟨r,v,f⟩
  let c := weight R x ⟨q,u,e⟩ ⊓ weight R x ⟨r,v,f⟩
  by_cases n : c = ⊥
  · rw [show weight R x ⟨q,u,e⟩ ⊓ weight R x ⟨r,v,f⟩ = ⊥ from n]; exact bot_le
  have l : c ≤ weight R x ⟨q,u,e⟩ := inf_le_left
  have k : c ≤ weight R x ⟨r,v,f⟩ := inf_le_right
  obtain ⟨s,t,m,_⟩ := compatible (p:=q) (q:=r) n (l.trans inf_le_left) (k.trans inf_le_left)
  have eq : u = v := fixed_inj n (same_trans (same_symm (l.trans inf_le_right))
    (k.trans inf_le_right))
  subst v
  change c ≤ (fixed ((schedule R).table q u) ≈ᵣ fixed ((schedule R).table r u))
  rw [← (schedule R).coherent t e,← (schedule R).coherent m f]
  exact same_refl _

theorem comparison {p : Node} (h : cone p ≤ hypothesis R) (x y : RealB B) :
    cone p ≤ (R x y ↔ᵇ (value R x ≤ᵀᵇ value R y)) := by
  apply cone_force
  intro q l
  obtain ⟨a,t,u,hu⟩ := ground x q
  obtain ⟨b,k,v,hv⟩ := ground y a
  have g := (cone_mono ((k.trans t).trans l)).trans h
  obtain ⟨c,m,e⟩ := dense_domain R g u
  obtain ⟨r,j,f⟩ := dense_domain R ((cone_mono m).trans g) v
  have eu := monotone j e
  have ax := (cone_mono ((j.trans m).trans k)).trans hu
  have ay := (cone_mono (j.trans m)).trans hv
  have bx := value_at R ax eu
  have by' := value_at R ay f
  have comp := ((schedule R).table_solves r).1.compare eu f
  refine ⟨r,((j.trans m).trans k).trans t,cone_equiv ?_⟩
  intro s d
  have o := cone_mono d
  constructor
  · intro w
    have a' := R.move (o.trans ax) (o.trans ay) w
    have b' := comp.mp (reflect d (of_dom f).2 a')
    exact red_move (ground_red b') (o.trans (same_symm bx)) (o.trans (same_symm by'))
  · intro w
    have b' := red_ground (cone_ne s) (red_move w (o.trans bx) (o.trans by'))
    exact R.move (o.trans (same_symm ax)) (o.trans (same_symm ay)) (rel_mono d (comp.mpr b'))

theorem yes : ⊤ ≤ statement B := by
  apply statement_of
  intro T _ n h
  obtain ⟨p,l⟩ := ro_dense n
  exact ⟨_,l,cone_ne p,⟨value T,comparison T (l.trans h)⟩⟩

open Fol bSet
open scoped Flypitch

theorem irrefutable : ¬ (ZFC ⊢ₛ' (bd_not conjecture : sentence L_ZFC)) :=
  positive_bridge B yes

end Sacks.Collapse
