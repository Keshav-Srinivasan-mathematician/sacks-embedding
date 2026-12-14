import Sacks.Padding

/-! Pull a graph on real representatives back along the size witness.
All constructions here are explicit Boolean names. -/

set_option autoImplicit false
noncomputable section
namespace Sacks.Domain
open Fol bSet Syntax
open scoped Flypitch

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {X R A : bSet B} {i j : X.type} {x y u v : RealB B} {p q : B} {G : RelB B}

def comp (X A : bSet B) (G : RelB B) (i : X.type) (u : RealB B) :=
  ⨆ x, Mark X A i x ⊓ G x u

def pull (X A : bSet B) (G : RelB B) := bSet.mk (X.type × RealB B)
  (fun z => pair (X.func z.1) (nomega z.2)) (fun z => comp X A G z.1 z.2)

theorem pulled (X A : bSet B) (G : RelB B) (i : X.type) (u : RealB B) :
    Mark X (pull X A G) i u = comp X A G i u := by
  unfold Mark
  rw [mem_unfold]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨j,v⟩
    change comp X A G j v ⊓ (pair (X.func i) (nomega u) =ᴮ pair (X.func j) (nomega v))
      ≤ comp X A G i u
    apply force_dense
    intro r h n
    obtain ⟨a,b,l,bn,g⟩ := pickB n (h.trans inf_le_left)
    obtain ⟨e,f⟩ := pair_eq_pair_iff.mp (l.trans (h.trans inf_le_right))
    rw [real_eq] at f
    exact ⟨b,l,bn,le_iSup_of_le a (le_inf
      (pair_move (bv_symm e) (by simp [bv_eq_refl]) (g.trans inf_le_left))
      (G.move (same_refl _) (same_symm f) (g.trans inf_le_right)))⟩
  · refine le_iSup_of_le (i,u) (le_inf le_rfl ?_)
    change comp X A G i u ≤ (pair (X.func i) (nomega u) =ᴮ pair (X.func i) (nomega u))
    simp [bv_eq_refl]

theorem on_labels (o : p ≤ order X R) (a : p ≤ injection X A)
    (g : p ≤ realizes (pad X R A) G)
    (hx : p ≤ label X A i x) (hy : p ≤ label X A j y)
    (hu : p ≤ G x u) (hv : p ≤ G y v) :
    p ≤ (E X R i j ↔ᵇ (u ≤ᵀᵇ v)) := by
  have z := g.trans inf_le_right
  simp only [le_iInf_iff] at z
  have d := iff_iff.mp (mpB (z x y u v) (le_inf hu hv))
  apply iff_iff.mpr
  intro q l
  exact ⟨fun h => (d q l).mp (into (l.trans hx) (l.trans hy) h),
    fun h => reflects (l.trans o) (l.trans a) (l.trans hx) (l.trans hy) ((d q l).mpr h)⟩

theorem pull_valid (o : p ≤ order X R) (a : p ≤ injection X A)
    (g : p ≤ realizes (pad X R A) G) : p ≤ embed X R (pull X A G) := by
  apply le_inf
  · apply introX
    intro i q l _ u
    apply force_iSup
    intro b t n
    obtain ⟨x,r,d,rn,hx⟩ := pickB n (t.trans (useX (l.trans (a.trans inf_le_left)) u))
    obtain ⟨y,s,e,sn,hy⟩ := pickB rn ((d.trans (t.trans l)).trans
      (le_iInf_iff.mp (g.trans inf_le_left) x))
    exact ⟨y,s,e.trans d,sn,by rw [pulled]; exact le_iSup_of_le x (le_inf (e.trans hx) hy)⟩
  · refine introX fun i q l _ hi => introX fun j r k _ hj =>
      le_iInf fun u => le_iInf fun v => imp_intro fun b z _ h => ?_
    rw [pulled,pulled] at h
    apply force_dense
    intro w d n
    obtain ⟨x,c,e,cn,t⟩ := pickB n (d.trans (h.trans inf_le_left))
    obtain ⟨y,m,f,mn,s⟩ := pickB cn ((e.trans d).trans (h.trans inf_le_right))
    have bsub := (f.trans e).trans (d.trans z)
    have sub := bsub.trans (k.trans l)
    exact ⟨m,f.trans e,mn,on_labels (sub.trans o) (sub.trans a) (sub.trans g)
      (le_inf (bsub.trans (k.trans hi)) (f.trans (t.trans inf_le_left)))
      (le_inf (bsub.trans hj) (s.trans inf_le_left))
      (f.trans (t.trans inf_le_right)) (s.trans inf_le_right)⟩

theorem to_arbitrary (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    statement B ≤ assertions B := by
  refine le_iInf fun X => le_iInf fun R => imp_intro fun p l _ h => ?_
  apply force_iSup
  intro q t n
  obtain ⟨A,r,v,rn,a⟩ := pickB n (t.trans ((h.trans inf_le_right).trans inf_le_right))
  have o := (v.trans t).trans (h.trans inf_le_left)
  have c := (v.trans t).trans ((h.trans inf_le_right).trans inf_le_left)
  have b : r ≤ hypothesis (pad X R A) := le_inf (order_pad o a) (count_pad a c)
  have g := mpB (le_iInf_iff.mp ((v.trans t).trans l) (pad X R A)) b
  obtain ⟨G,w,d,wn,hG⟩ := pickB rn g
  exact ⟨_,_,d.trans v,wn,pull_valid (d.trans o) (d.trans a) hG⟩

end Sacks.Domain
