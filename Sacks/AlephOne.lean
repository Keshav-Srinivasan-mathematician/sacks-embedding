import Sacks.Schedule
import Sacks.Delta

/-!
# The positive theorem for orders of size at most ℵ₁

Here no forcing is involved. Inject the order into Cantor space and assign
it stages below ω₁. At each stage take the downward closure of all points
listed so far. It is countable. Apply the same coherent extension theorem
as in the positive Boolean model.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.SmallOrder
open Cardinal OrderDual

abbrev Time := (ℵ_ 1 : Cardinal.{0}).ord.ToType

theorem count_initial (t : Time) : (Set.Iic t).Countable := by
  rw [← Set.Iio_insert]
  apply Set.Countable.insert
  apply Set.countable_coe_iff.mp
  apply mk_le_aleph0_iff.mp
  apply lt_aleph_one_iff.mp
  have h := Ordinal.typein_lt_type (α:=(ℵ_ 1 : Cardinal.{0}).ord.ToType) (· < ·) t
  rw [Ordinal.type_toType,lt_ord,Ordinal.card_typein] at h
  exact h

variable {P : Type} [PartialOrder P] (e : P ↪ Bits) (τ : P ↪ Time)

def portion (t : Time) : Set P := ⋃ x ∈ τ ⁻¹' Set.Iic t, Set.Iic x

theorem portion_iff {t : Time} {x : P} :
    x ∈ portion τ t ↔ ∃ y, τ y ≤ t ∧ x ≤ y := by
  simp [portion]

def rel (x y : Bits) := ∃ a b : P, e a = x ∧ e b = y ∧ a ≤ b

theorem on_range {a b : P} : rel e (e a) (e b) ↔ a ≤ b := by
  refine ⟨?_,fun h => ⟨a,b,rfl,rfl,h⟩⟩
  rintro ⟨u,v,h,k,g⟩
  rwa [← e.injective h,← e.injective k]

variable (c : ∀ x : P, (Set.Iic x).Countable)

def schedule (c : ∀ x : P, (Set.Iic x).Countable) : Diagram.Schedule Timeᵒᵈ where
  wf := (wellFounded_lt (α:=Time))
  chain := fun _ _ => le_total _ _
  dom t := e '' portion τ (ofDual t)
  ct t := Set.Countable.image (((count_initial (ofDual t)).preimage τ.injective).biUnion
    (fun x _ => c x)) _
  R _ := rel e
  laws := by
    intro p
    constructor
    · rintro _ ⟨x,_,rfl⟩
      exact (on_range e).mpr le_rfl
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ _ ⟨z,_,rfl⟩ h k
    exact (on_range e).mpr (((on_range e).mp h).trans ((on_range e).mp k))
  mono := by
    intro p q l
    rintro _ ⟨x,h,rfl⟩
    obtain ⟨y,k,g⟩ := (portion_iff τ).mp h
    exact ⟨x,(portion_iff τ).mpr ⟨y,k.trans l,g⟩,rfl⟩
  stable := fun _ _ _ _ _ => Iff.rfl
  down := by
    intro p q _
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,h,rfl⟩ g
    obtain ⟨z,k,u⟩ := (portion_iff τ).mp h
    exact ⟨x,(portion_iff τ).mpr ⟨z,k,((on_range e).mp g).trans u⟩,rfl⟩

include c

theorem present (x : P) : e x ∈ (schedule e τ c).dom (toDual (τ x)) :=
  ⟨x,(portion_iff τ).mpr ⟨x,le_rfl,le_rfl⟩,rfl⟩

theorem represent (size : #P ≤ ℵ_ 1) :
    ∃ f : P → Bits, ∀ x y, x ≤ y ↔ TR (f x) (f y) := by
  have cp : #P ≤ #Bits := size.trans
    (aleph_one_le_iff.mpr ((cantor _).trans_eq cont_eq.symm))
  obtain ⟨a⟩ := (le_def P Bits).mp cp
  obtain ⟨b⟩ := (le_def P Time).mp (size.trans (mk_ord_toType _).ge)
  let S := schedule a b c
  refine ⟨fun x => S.table (toDual (b x)) (a x),fun x y => ?_⟩
  let p := min (toDual (b x)) (toDual (b y))
  have u : p ≤ toDual (b x) := min_le_left ..
  have v : p ≤ toDual (b y) := min_le_right ..
  have i := present a b c x
  have j := present a b c y
  dsimp only
  rw [← S.coherent u i,← S.coherent v j]
  exact (on_range a).symm.trans ((S.table_solves p).1.compare (S.mono u i) (S.mono v j))

end Sacks.SmallOrder
