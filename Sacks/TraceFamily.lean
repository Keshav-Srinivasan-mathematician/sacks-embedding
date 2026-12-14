import Sacks.Negative

/-!
# The finite-join result indexed by countable subsets

A subset of the fixed label set is given by one Boolean membership value
per label. An enumeration of that subset is a sequence of partial names
for labels, covering it exactly. A single entry cannot name two distinct
labels at once. Both the subset and its enumeration may be new.

This version does not assume that the inputs are distinct or that any top
elements exist. Distinctness follows already from the singleton traces.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks

variable {B I : Type} [CompleteBooleanAlgebra B] {p q : B}

def which (n : Nat) : Fin 13 := ⟨n.unpair.1 % 13,Nat.mod_lt _ (by decide)⟩

def interleave (u : Report) := decide
  ((tape u.2.2.1 (which u.1))[u.1.unpair.2]? = some u.2.1)

theorem interleave_prim : Primrec interleave := by
  have a : Primrec which := Primrec.encode_iff.mp
    (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 13))
  exact Primrec.eq.decide.comp (Primrec.list_getElem?.comp
    (pr_tape (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (a.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
    (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))

theorem interleave_joint (s : Fin 13 → RealB B) : Joint p (join13 s) s interleave := by
  refine ⟨interleave_prim,?_,?_⟩
  · intro n b v k e q _ _ h
    simp only [interleave,decide_eq_true_eq] at e
    obtain ⟨l,g⟩ := List.getElem?_eq_some_iff.mp e
    have w := match_iff.mp (h (which n)) _ l
    rw [fill_at _ _ l,g] at w
    exact w
  · intro n q _ m
    obtain ⟨r,l,rn,f,g⟩ := joint_decide s m (n.unpair.2 + 1)
    obtain ⟨v,h⟩ := tapes_exist (fun i => start (f i) (n.unpair.2 + 1))
    exact ⟨f (which n) n.unpair.2,v,0,by simp [interleave,h,start],r,l,rn,
      fun i => by rw [h]; exact g i⟩

/-- A single intermediate computation is a special case of joint substitution. -/
theorem red_trans {x y z : RealB B} (a : p ≤ (x ≤ᵀᵇ y)) (b : p ≤ (y ≤ᵀᵇ z)) :
    p ≤ (x ≤ᵀᵇ z) := by
  apply force_dense
  intro q l n
  obtain ⟨e,r,k,m,h⟩ := pickB n (l.trans a)
  let P (v : Report) := raw e v.1 v.2.1 (tape v.2.2.1 ()) v.2.2.2
  have c : Joint r x (fun _ : Unit => y) P := by
    refine ⟨pr_raw (Primrec.const _) Primrec.fst (Primrec.fst.comp Primrec.snd)
      (pr_tape (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const ()))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)),?_,?_⟩
    · intro i d v j u t g _ w
      exact (computes_iff.mp h i d t g).mpr (hit_of u (w ()))
    intro i t g tn
    obtain ⟨s,d,sn,o,w⟩ := match_decide x tn (i+1)
    have eq := (computes_iff.mp h i (o i) s (d.trans g)).mp
      (match_start.mp w i (Nat.lt_succ_self i))
    obtain ⟨u,j,u',a,f,an,v⟩ := pick_hit sn eq
    obtain ⟨V,hV⟩ := tapes_exist (fun _ : Unit => u)
    exact ⟨o i,V,j,by simpa only [P,hV] using u',a,f.trans d,an,fun b => by rw [hV]; exact v⟩
  exact ⟨r,k,m,c.substitute (fun _ => (k.trans l).trans b)⟩

/-- The interleaving is a least upper bound in Boolean Turing reducibility. -/
theorem join13_le {s : Fin 13 → RealB B} {x : RealB B} :
    p ≤ (join13 s ≤ᵀᵇ x) ↔ ∀ i, p ≤ (s i ≤ᵀᵇ x) := by
  refine ⟨fun h i => ?_,(interleave_joint s).substitute⟩
  exact red_trans (projection s i) h

/-- Countability at p, including finite sets and the empty set. -/
def Listed (p : B) (A : I → B) : Prop :=
  ∃ f : Nat → I → B,
    (∀ n i j, i ≠ j → p ≤ (f n i ⊓ f n j)ᶜ) ∧
    ∀ i, ∀ q ≤ p, q ≤ A i ↔ q ≤ ⨆ n, f n i

abbrev Subsets (p : B) (I : Type) := {A : I → B // Listed p A}

/-- A real for each label and a real for each name of a countable subset. -/
structure TraceFamily (p : B) (I : Type) where
  x : I → RealB B
  b : Subsets p I → RealB B
  trace : ∀ A i, ∀ q ≤ p, q ≤ (x i ≤ᵀᵇ b A) ↔ q ≤ A.val i

namespace TraceFamily

def single (p : B) (i : I) : Subsets p I := by
  classical
  let f (j : I) : B := if i = j then ⊤ else ⊥
  refine ⟨f,fun _ => f,?_,fun _ _ _ => by rw [iSup_const]⟩
  intro n j k ne
  by_cases e : i = j
  · subst j
    simp [f,ne]
  simp [f,e]

theorem distinct (D : TraceFamily p I) (i j : I) (ne : i ≠ j) :
    p ≤ (D.x i ≈ᵣ D.x j)ᶜ := by
  apply notB_intro
  intro q l n e
  have a := (D.trace (single p i) i q l).mpr (by simp [single])
  have b := (D.trace (single p i) j q l).mp (red_move a e (same_refl _))
  simp [single,ne] at b
  exact n b

def entry (g : I → RealB B) (sep : ∀ i j, i ≠ j → p ≤ (g i ≈ᵣ g j)ᶜ)
    (s : Series B) : Subsets p I := by
  refine ⟨fun i => ⨆ n, (g i ≈ᵣ s n),fun n i => g i ≈ᵣ s n,?_,fun _ _ _ => Iff.rfl⟩
  intro n i j ne
  refine notB_intro fun _ l m h => impossible m
    (same_trans (h.trans inf_le_left) (same_symm (h.trans inf_le_right))) (l.trans (sep i j ne))

def toPattern (D : TraceFamily p I) (g : I → RealB B)
    (sep : ∀ i j, i ≠ j → p ≤ (g i ≈ᵣ g j)ᶜ) : Pattern p g where
  x := D.x
  b s := D.b (entry g sep s)
  distinct := D.distinct
  trace q l i s := D.trace (entry g sep s) i q l

end TraceFamily
end Sacks

namespace Sacks.Matching

/-- For arbitrary countable subsets as indices, and on any Boolean condition. -/
theorem thirteen_sets {u : B} (D : TraceFamily u I) (z : RealB B) :
    u ≤ ⨆ A : Fin 13 → Subsets u I, (z ≤ᵀᵇ join13 (fun i => D.b (A i))) := by
  let sep := fun i j (e : i ≠ j) => (show u ≤ (Blocks.Label i ≈ᵣ Blocks.Label j)ᶜ from
    le_top.trans (Cond.coord_sep i j e))
  let F := D.toPattern Blocks.Label sep
  apply force_dense
  intro q l qn
  obtain ⟨a,k⟩ := ro_dense qn
  refine ⟨_,k,cone_ne a,(finite_join (F.restrict (k.trans l)) z).trans ?_⟩
  exact iSup_le fun s => le_iSup_of_le (fun i => TraceFamily.entry Blocks.Label sep (s i)) le_rfl

end Sacks.Matching
