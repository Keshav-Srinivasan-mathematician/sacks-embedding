import Sacks.Pullback
import Sacks.Independence

/-!
The converse specialization to all reals, with identity labels and an
actual graph for each sequence of predecessors. Hence the two sentences
agree in every full Boolean-valued universe used here.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Domain
open Fol bSet Syntax
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {p : B}

def space (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.mk (RealB B) nomega (fun _ => ⊤)

theorem all_space {f : (space B).type → B} (h : ∀ i : RealB B, p ≤ f i) :
    p ≤ atX (space B) f := introX fun i _ l _ _ => l.trans (h i)

theorem space_order (R : bSet B) (h : p ≤ hypothesis (fromSet R)) :
    p ≤ order (space B) R := by
  refine le_inf (all_space fun i => order_refl h i) (le_inf
    (all_space fun i => all_space fun j => imp_intro fun q l _ g => ?_)
    (all_space fun i => all_space fun j => all_space fun k => imp_intro fun q l _ g => ?_))
  · change q ≤ (nomega i =ᴮ nomega j)
    rw [real_eq]
    exact order_anti (l.trans h) (g.trans inf_le_left) (g.trans inf_le_right)
  exact order_trans (x:=i) (y:=j) (z:=k) (l.trans h) (g.trans inf_le_left) (g.trans inf_le_right)

def identity (B : Type) [NontrivialCompleteBooleanAlgebra B] : bSet B :=
  bSet.mk (RealB B) (fun x => pair (nomega x) (nomega x)) (fun _ => ⊤)

theorem mark_id {x y : RealB B} :
    p ≤ Mark (space B) (identity B) x y ↔ p ≤ (x ≈ᵣ y) := by
  change p ≤ (pair (nomega x) (nomega y) ∈ᴮ identity B) ↔ _
  rw [mem_unfold,← real_eq]
  constructor
  · intro h
    apply force_dense
    intro q l n
    obtain ⟨z,r,k,rn,t⟩ := pickB n (l.trans h)
    have eq : r ≤ (pair (nomega x) (nomega y) =ᴮ pair (nomega z) (nomega z)) :=
      t.trans inf_le_right
    obtain ⟨a,b⟩ := pair_eq_pair_iff.mp eq
    exact ⟨_,k,rn,bv_trans a (bv_symm b)⟩
  intro h
  exact le_iSup_of_le x (le_inf le_top (pair_congr (by simp [bv_eq_refl]) (bv_symm h)))

theorem space_injection (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    ⊤ ≤ injection (space B) (identity B) := by
  refine le_inf (all_space fun x => le_iSup_of_le x (mark_id.mpr (same_refl _)))
    (all_space fun x => all_space fun y => le_iInf fun u => le_iInf fun v =>
      imp_intro fun p _ _ h => ?_)
  have e := mark_id.mp (h.trans inf_le_left : p ≤ Mark (space B) (identity B) x u)
  have d := mark_id.mp (h.trans inf_le_right : p ≤ Mark (space B) (identity B) y v)
  change p ≤ ((nomega x =ᴮ nomega y) ↔ᵇ (u ≈ᵣ v))
  rw [real_eq]
  exact iff_iff.mpr fun q l => ⟨fun a => same_trans (same_trans (l.trans (same_symm e)) a)
    (l.trans d),fun a => same_trans (same_trans (l.trans e) a) (l.trans (same_symm d))⟩

def listGraph (s : RealB B) : bSet B :=
  bSet.mk Nat (fun i => pair (of_nat i) (nomega (row s i))) (fun _ => ⊤)

theorem lists_graph {s y : RealB B} {k : Nat} :
    p ≤ Lists (space B) (listGraph s) k y ↔ p ≤ (y ≈ᵣ row s k) := by
  change p ≤ (pair (of_nat k) (nomega y) ∈ᴮ listGraph s) ↔ _
  rw [mem_unfold,← real_eq]
  constructor
  · intro h
    apply force_dense
    intro q l n
    obtain ⟨i,r,t,rn,g⟩ := pickB n (l.trans h)
    have eq : r ≤ (pair (of_nat k) (nomega y) =ᴮ pair (of_nat i) (nomega (row s i))) :=
      g.trans inf_le_right
    obtain ⟨a,b⟩ := pair_eq_pair_iff.mp eq
    have e : k = i := by
      by_contra bad
      rw [of_nat_inj' bad] at a
      exact rn (bot_unique a)
    exact ⟨r,t,rn,e.symm ▸ b⟩
  exact fun h => le_iSup_of_le k (le_inf le_top (pair_congr (by simp [bv_eq_refl]) h))

theorem space_count (R : bSet B) (h : p ≤ hypothesis (fromSet R)) :
    p ≤ count (space B) R := by
  apply all_space
  intro x
  apply force_iSup
  intro q l n
  obtain ⟨s,r,t,rn,g⟩ := pickB n (l.trans (order_countable h x))
  refine ⟨listGraph s,r,t,rn,le_inf
    (all_space fun y => imp_intro fun b k _ e => ?_)
    (le_iInf fun i => all_space fun y => all_space fun z => imp_intro fun b _ _ e => ?_)⟩
  · apply force_iSup
    intro c u cn
    obtain ⟨i,d,j,dn,w⟩ := pickB cn (u.trans (covered (y:=y) (k.trans g) e))
    exact ⟨i,d,j,dn,lists_graph.mpr w⟩
  · change b ≤ (nomega y =ᴮ nomega z)
    rw [real_eq]
    exact same_trans ((lists_graph (s:=s) (k:=i)).mp (e.trans inf_le_left))
      (same_symm ((lists_graph (s:=s) (k:=i)).mp (e.trans inf_le_right)))

theorem space_embed {R G : bSet B} (h : p ≤ embed (space B) R G) :
    p ≤ realizes (fromSet R) (fromSet G) := by
  refine le_inf (le_iInf fun x => useX (X:=space B) (i:=x) (h.trans inf_le_left) le_top)
    (le_iInf fun x => le_iInf fun y => ?_)
  exact useX (X:=space B) (i:=y) (useX (X:=space B) (i:=x) (h.trans inf_le_right) le_top) le_top

theorem from_arbitrary (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    assertions B ≤ statement B := by
  refine le_iInf fun R => imp_intro fun p l _ h => ?_
  let r := asSet R
  have t : p ≤ hypothesis (fromSet r) := by rw [show fromSet r = R from from_as R]; exact h
  have a := le_iInf_iff.mp (le_iInf_iff.mp l (space B)) r
  have u := mpB a (le_inf (space_order r t) (le_inf (space_count r t)
    (le_iSup_of_le (identity B) (le_top.trans (space_injection B)))))
  apply force_iSup
  intro q k n
  obtain ⟨G,w,d,wn,g⟩ := pickB n (k.trans u)
  have z := space_embed g
  rw [show fromSet r = R from from_as R] at z
  exact ⟨_,_,d,wn,z⟩

theorem equivalent (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    ⟦sentence⟧[V B] = ⟦conjecture⟧[V B] := by
  rw [value,conjecture_value]
  exact le_antisymm (from_arbitrary B) (to_arbitrary B)

theorem independence :
    (¬ (ZFC ⊢ₛ' sentence)) ∧ (¬ (ZFC ⊢ₛ' (bd_not sentence : Fol.sentence L_ZFC))) := by
  constructor
  · apply unprovable_of_model_neg (V Matching.B) bSet_models_ZFC nontrivial_bot_lt_top
    rw [forced_in,boolean_realize_sentence_not,equivalent,conjecture_value]
    exact Matching.no
  · apply unprovable_of_model_neg (V Collapse.B) bSet_models_ZFC nontrivial_bot_lt_top
    rw [forced_in_not,forced_in,equivalent,conjecture_value]
    exact Collapse.yes

theorem consistency :
    SentTheory.is_consistent (insert sentence ZFC) ∧
    SentTheory.is_consistent (insert (bd_not sentence : Fol.sentence L_ZFC) ZFC) := by
  constructor
  · apply consistent_insert Collapse.B
    rw [forced_in,equivalent,conjecture_value]
    exact Collapse.yes
  · apply consistent_insert Matching.B
    rw [forced_in,boolean_realize_sentence_not,equivalent,conjecture_value]
    exact Matching.no

end Sacks.Domain
