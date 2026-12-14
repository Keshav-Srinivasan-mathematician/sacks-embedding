import Sacks.Independence
import Sacks.Transcript

/-!
# What the sentence says in the ordinary two-valued universe

We prove the equivalence with the question phrased using actual partial
orders, cardinality, countable principal ideals and mathlib order embeddings.
This checks the presentation by all reals, sequences of columns and graphs
on representatives. The two forcing proofs use the general Boolean
interpretation in `conjecture_value`.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks
open Cardinal Classical
open scoped Computability

def degreeOf (x : Bits) : TuringDegree := toAntisymmetrization TuringReducible (binary x)

/-- The usual degrees of subsets of ℕ. Mathlib also has degrees of
partial functions, so take exactly the range of the binary oracles. -/
abbrev Degrees := ↥(Set.range degreeOf)

def deg (x : Bits) : Degrees := ⟨degreeOf x,Set.mem_range_self x⟩

theorem deg_le (x y : Bits) : deg x ≤ deg y ↔ TR x y :=
  (TR_iff_turingReducible x y).symm

/-- Sacks's question, with no coding of the domain or of the embedding. -/
def question : Prop := ∀ (P : Type) [PartialOrder P],
  #P ≤ 2 ^ ℵ₀ → (∀ x : P, (Set.Iic x).Countable) → Nonempty (P ↪o Degrees)

namespace Standard

abbrev X := RealB Prop
def bits (x : X) : Bits := fun i => decide (x i)
@[simp] theorem bits_fixed (x : Bits) : bits (fixed x) = x := by
  funext i
  simp [bits,fixed]
@[simp] theorem fixed_bits (x : X) : fixed (bits x) = x := by
  funext i
  simp [bits,fixed]

theorem size : #X = 2 ^ ℵ₀ :=
  (mk_congr (show X ≃ Bits from ⟨bits,fixed,fixed_bits,bits_fixed⟩)).trans cont_eq

theorem eq_name {x y : X} (h : ⊤ ≤ (x ≈ᵣ y)) : x = y := by
  funext n
  exact propext (by simpa using (same_iff.mp h n ⊤ le_rfl))

theorem nonzero {p : Prop} (h : p ≠ ⊥) : p = ⊤ := by simpa using h

theorem take {A : Type} {f : A → Prop} (h : ⊤ ≤ ⨆ i, f i) : ∃ i, ⊤ ≤ f i := by
  simpa [iSup_Prop_eq] using h

def rel (r : X → X → Prop) : RelB Prop where
  val := r
  move := by
    intro p x y u v a b h
    by_cases g : p = ⊥
    · rw [g]; exact bot_le
    rw [nonzero g] at a b
    rw [← eq_name a,← eq_name b]
    exact h

theorem as_order (r : X → X → Prop) (re : ∀ x, r x x)
    (an : ∀ {x y}, r x y → r y x → x = y)
    (tr : ∀ {x y z}, r x y → r y z → r x z)
    (ct : ∀ x, {y | r y x}.Countable) : ⊤ ≤ hypothesis (rel r) := by
  refine le_inf (le_inf (le_inf (le_iInf fun x _ => re x) ?_) ?_) ?_
  · refine le_iInf fun x => le_iInf fun y => imp_intro fun p _ n h => ?_
    rw [nonzero n] at h
    rw [an (h trivial).1 (h trivial).2]
    exact same_refl _
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun z => imp_intro fun p _ _ h => ?_
    exact fun t => tr (h t).1 (h t).2
  · apply le_iInf
    intro x
    obtain ⟨f,e⟩ := (ct x).exists_eq_range ⟨x,re x⟩
    refine le_iSup_of_le (pack f) (le_iInf fun y => imp_intro fun p _ n h => ?_)
    rw [nonzero n] at h
    obtain ⟨i,g⟩ := Set.mem_range.mp (show y ∈ Set.range f from
      e ▸ (show y ∈ {a | r a x} from h trivial))
    exact le_iSup_of_le i (by rw [row_pack,g]; exact same_refl _)

theorem as_degree (x y : X) : deg (bits x) ≤ deg (bits y) ↔ ⊤ ≤ (x ≤ᵀᵇ y) := by
  rw [deg_le]
  have h : TR (bits x) (bits y) ↔
      (⊤ : Prop) ≤ (fixed (bits x) ≤ᵀᵇ fixed (bits y)) :=
    ⟨ground_red,red_ground top_ne_bot⟩
  simpa only [fixed_bits] using h

section
variable {P : Type} [PartialOrder P] (e : P ↪ X)

/-- Add isolated points outside the range of the given injection. -/
def pad (x y : X) : Prop := x = y ∨ ∃ a b : P, e a = x ∧ e b = y ∧ a ≤ b

theorem inside (a b : P) : pad e (e a) (e b) ↔ a ≤ b := by
  refine ⟨?_,fun h => .inr ⟨a,b,rfl,rfl,h⟩⟩
  rintro (h|⟨i,j,u,v,t⟩)
  · exact (e.injective h).le
  · rwa [← e.injective u,← e.injective v]

theorem padded (ct : ∀ x : P, (Set.Iic x).Countable) : ⊤ ≤ hypothesis (rel (pad e)) := by
  refine as_order _ (fun _ => .inl rfl) ?_ ?_ ?_
  · rintro _ _ (rfl|⟨a,b,rfl,rfl,h⟩) u
    · rfl
    exact congrArg e (le_antisymm h ((inside _ _ _).mp u))
  · rintro _ _ _ (rfl|⟨a,b,rfl,rfl,h⟩) u
    · exact u
    rcases u with rfl|⟨c,d,w,rfl,t⟩
    · exact (inside e a b).mpr h
    exact (inside e a d).mpr (h.trans ((e.injective w).ge.trans t))
  · intro x
    by_cases u : ∃ b, e b = x
    · obtain ⟨b,rfl⟩ := u
      apply (ct b).image e |>.mono
      rintro y (rfl|⟨a,c,rfl,h,t⟩)
      · exact ⟨b,le_rfl,rfl⟩
      exact ⟨a,t.trans (e.injective h).le,rfl⟩
    · apply (Set.countable_singleton x).mono
      rintro y (h|⟨a,b,_,h,_⟩)
      · exact h
      exact (u ⟨b,h⟩).elim

end

theorem read (h : ⊤ ≤ statement Prop) : question := by
  intro P inst b ct
  obtain ⟨e⟩ := (Cardinal.le_def P X).mp (b.trans size.ge)
  let R := rel (pad e)
  obtain ⟨G,a⟩ := take (mpB (le_iInf_iff.mp h R) (padded e ct))
  obtain ⟨F⟩ := select_embedding a
  refine ⟨OrderEmbedding.ofMapLEIff (fun i => deg (bits (F.f (e i)))) (fun i j => ?_)⟩
  rw [as_degree,← F.compare le_rfl]
  change (⊤ ≤ pad e (e i) (e j)) ↔ _
  simpa only [inside] using (show (⊤ ≤ (i ≤ j)) ↔ i ≤ j by simp)

theorem write (h : question) : ⊤ ≤ statement Prop := by
  apply statement_of
  intro R p n r
  obtain rfl := nonzero n
  let ord : PartialOrder X := {
    lt := fun x y => (⊤ ≤ R x y) ∧ ¬(⊤ ≤ R y x)
    le := fun x y => ⊤ ≤ R x y
    le_refl := order_refl r
    le_trans := fun _ _ _ => order_trans r
    le_antisymm := fun _ _ a b => eq_name (order_anti r a b) }
  have ct (x : X) : (@Set.Iic X ord.toPreorder x).Countable := by
    obtain ⟨s,v⟩ := take (order_countable r x)
    apply (Set.countable_range (row s)).mono
    intro y hy
    obtain ⟨i,g⟩ := take (covered (y:=y) v hy)
    exact ⟨i,(eq_name g).symm⟩
  obtain ⟨f⟩ := @h X ord size.le ct
  have repr (x : X) : ∃ a, deg a = f x := by
    obtain ⟨a,v⟩ := (f x).property
    exact ⟨a,Subtype.ext v⟩
  choose a ha using repr
  refine ⟨⊤,le_rfl,top_ne_bot,⟨fun x => fixed (a x),fun x y => iff_intro ?_⟩⟩
  intro q _ qn
  rw [nonzero qn,← as_degree,bits_fixed,bits_fixed,ha,ha]
  exact (@OrderEmbedding.le_iff_le X Degrees ord.toPreorder _ f x y).symm

end Standard

open Fol bSet
open scoped Flypitch
local instance : NontrivialCompleteBooleanAlgebra Prop := ⟨bot_lt_top⟩

/-- Sanity check in the two-valued set universe, using the *same*
first-order sentence as in both independence proofs. -/
theorem interpretation : (⊤ ⊩[V Prop] conjecture) ↔ question := by
  rw [forced_in,conjecture_value]
  exact ⟨Standard.read,Standard.write⟩

end Sacks
