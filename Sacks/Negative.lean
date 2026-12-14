import Sacks.Thirteen

/-! The negative Boolean model. Pull the decoder's perfect set back to
a condition and verify the Boolean computation by finite oracle use. -/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Cond

namespace Matching
variable {p : P} {F : Pattern (cone p) Blocks.Label}

theorem Stage.code (H : Stage F) (d : Bits) :
    ∃ r ≤ p, ∃ (t : Channel → Series B) (i j : Nat), i < j ∧
      Decodes (cone r) (fun c => F.b (t c)) d i j := by
  obtain ⟨S,i,j,bound,ij,perf,ok⟩ := H.readings.coding d
  let T (n) : Tree := ⟨S n,perf n⟩
  let r := H.C.restrict H.q T
  have sub : r ≤ H.q := H.C.sub H.q T
  refine ⟨r,sub.trans H.le,fun c => seq (H.g c).a,i,j,ij,fun n => ⟨bound n,?_⟩⟩
  intro u l un o g
  obtain ⟨q,k,v⟩ := cone_refine un l
  obtain ⟨x,hx,w⟩ := H.C.lift (q.inside.mono k)
  have a (c : Channel) : Agree (bound n) (H.readings.oracle x c.1 c.2) (o c.1 c.2) := by
    have e := (H.g c).br.eq_of (x:=H.C.place H.q x) (y:=q.point)
      (fun m hm => w m (H.brSub c hm))
    change Agree _ ((H.g c).br.f (H.C.place H.q x)) _
    rw [e]
    exact ((H.g c).br.force_prefix ((k.trans sub).trans (H.sub c))).mp
      (v.trans (g c)) _ q.inside
  rw [← decoder_use (o:=H.readings.oracle x) (o':=o) (fun s b => a (s,b)) i j n]
  exact (ok _ hx n).1

/-- The second reduction. It holds for each ground real, with the actual
twelve middle names and integer parameters chosen after strengthening. -/
theorem second_part (F : Pattern (cone p) Blocks.Label) (d : Bits) :
    ∃ r ≤ p, ∃ (t : Channel → Series B) (i j : Nat), i < j ∧
      Decodes (cone r) (fun c => F.b (t c)) d i j :=
  (Classical.choice (stage F)).code d

/-- For each target there are thirteen middle images such that *every*
upper bound of these images computes the target. The Boolean join quantifies
over tuples of names, which may vary on a maximal antichain. -/
theorem finite_cover (F : Pattern (cone p) Blocks.Label) (z : Name I) :
    cone p ≤ ⨆ s : Fin 13 → Series B, dominates z (fun i => F.b (s i)) := by
  apply cone_force
  intro q l
  let G := F.restrict (cone_mono l)
  obtain ⟨a,m,s,h⟩ := first_part G z
  let D := G.restrict (cone_mono m)
  obtain ⟨r,k,t,_,_,_,g⟩ := second_part D (table (cone a) z (D.b s))
  have v := D.combine_thirteen s h t (cone_mono k) g
  exact ⟨r,k.trans m,le_iSup_of_le (tuple13 s t) v⟩

/-- Explicit thirteen-fold computable join. Only distinctness and the
exact trace property are required of F. No top elements are assumed. -/
theorem finite_join (F : Pattern (cone p) Blocks.Label) (z : Name I) :
    cone p ≤ ⨆ s : Fin 13 → Series B, (z ≤ᵀᵇ join13 (fun i => F.b (s i))) :=
  (finite_cover F z).trans (iSup_mono fun _ => to_join le_rfl)

theorem no_embedding (u : B) (un : u ≠ ⊥) (E : Embedding u (Obstruction.order B)) : False := by
  obtain ⟨p,l⟩ := ro_dense un
  obtain ⟨G⟩ := E.restrict l
  obtain ⟨F,z,av⟩ := pattern_of (g:=Blocks.Label)
    (fun i j ne => le_top.trans (coord_sep i j ne)) G
  exact F.obstruction av (cone_ne p) (finite_cover F z)

theorem no : ⊤ ≤ (statement B)ᶜ :=
  refute_of (Obstruction.order B) (le_inf Obstruction.order_ok Obstruction.local_ok) no_embedding

end Matching
end Sacks
