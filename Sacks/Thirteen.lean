import Sacks.Witness

/-!
# Joining thirteen reals

A join repeats the thirteen columns periodically. We give the actual oracle
projection programs. The useful conclusion for the order argument is stronger
than a reduction to a specified code for the join. Every common upper bound
of the thirteen images must compute the target.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks

variable {B I : Type} [CompleteBooleanAlgebra B] {p q : B} {g : I → RealB B}

/-- One real coding the tuple by computable interleaving. -/
def join13 (s : Fin 13 → RealB B) : RealB B := pack (repeat13 s)

theorem projection (s : Fin 13 → RealB B) (i : Fin 13) : p ≤ (s i ≤ᵀᵇ join13 s) := by
  let f := Nat.pair i.val
  have hf : Primrec f := pairPR.comp (Primrec.const _) Primrec.id
  have eq (k) : s i k = join13 s (f k) := by simp [join13,pack,f]
  let P (z : Ticket) := decide (z.2.2.1[f z.1]? = some z.2.1)
  have hp : Primrec P := Primrec.eq.decide.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (hf.comp Primrec.fst)) (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
  apply red_of_PR hp
  · intro n b w k t q _ _ a
    simp only [P,decide_eq_true_eq] at t
    obtain ⟨h,e⟩ := List.getElem?_eq_some_iff.mp t
    have m := match_iff.mp a (f n) h
    rw [fill_at _ _ h,e] at m
    rw [eq]
    exact m
  · intro n q _ qn
    obtain ⟨r,l,rn,o,h⟩ := match_decide (join13 s) qn (f n + 1)
    exact ⟨o (f n),start o (f n + 1),0,by simp [P,start],r,l,rn,h⟩

/-- One recovery real and the twelve coding reals, in any fixed order. -/
def numbering : Fin 13 ≃ Option Channel := Fintype.equivOfCardEq (by decide)

def tuple13 (s : Series B) (t : Channel → Series B) (k : Fin 13) : Series B :=
  (numbering k).elim s t

/-- Every common Turing upper bound of the tuple computes z. -/
def dominates (z : RealB B) (s : Fin 13 → RealB B) : B :=
  ⨅ u, ((⨅ i, (s i ≤ᵀᵇ u)) ⇒ᵇ (z ≤ᵀᵇ u))

theorem to_join {s : Fin 13 → RealB B} {z : RealB B}
    (h : p ≤ dominates z s) : p ≤ (z ≤ᵀᵇ join13 s) :=
  mpB (le_iInf_iff.mp h _) (le_iInf (projection s))

namespace Pattern

variable (F : Pattern p g)

theorem combine_thirteen {z : RealB B} (s : Series B) (a : CanRead p z (F.b s))
    (t : Channel → Series B) {i j : Nat} (l : q ≤ p)
    (h : Decodes q (fun c => F.b (t c)) (table p z (F.b s)) i j) :
    q ≤ dominates z (fun k => F.b (tuple13 s t k)) := by
  refine le_iInf fun u => imp_intro fun r m _ w => ?_
  have hu (k : Option Channel) : r ≤ (F.b (k.elim s t) ≤ᵀᵇ u) := by
    obtain ⟨j,rfl⟩ := numbering.surjective k
    exact le_iInf_iff.mp w j
  have d : Decodes r (fun c => F.b (t c)) (table p z (F.b s)) i j := by
    intro n
    obtain ⟨k,b⟩ := h n
    exact ⟨k,fun v g => b v (g.trans m)⟩
  have g' := d.reduces (t:=u) (fun c => hu (some c))
  have J := table_joint a
  have G : Joint r z (fun b : Bool => if b then fixed (table p z (F.b s)) else F.b s)
      tableQuery :=
    ⟨J.prim,fun a b v k y r h => J.sound a b v k y r (h.trans (m.trans l)),
      fun a r h => J.total a r (h.trans (m.trans l))⟩
  exact G.substitute (t:=u) fun b => by cases b; exact hu none; exact g'

theorem obstruction {z : RealB B} (av : F.Avoids z) (pn : p ≠ ⊥)
    (h : p ≤ ⨆ s : Fin 13 → Series B, dominates z (fun i => F.b (s i))) : False := by
  obtain ⟨s,q,l,qn,d⟩ := pickB pn h
  obtain ⟨u,g,t⟩ := av s
  exact impossible qn (mpB (le_iInf_iff.mp d u) (le_iInf fun i => l.trans (g i))) (l.trans t)

end Pattern
end Sacks
