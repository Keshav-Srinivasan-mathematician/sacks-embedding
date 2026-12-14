import Sacks.Chart
import Sacks.Blocks

/-! Recovery of an arbitrary target by one middle point and one ground
table. The variation premise of the perfect-product lemma is deduced
from the exact traces. -/

set_option autoImplicit false
noncomputable section
namespace Sacks
open Classical Cond

namespace Chart
variable {I : Type} {p q : Cond I} {t z : Name I} (C : Chart I)

theorem essential (r : RealRead p t) (u : r.S ⊆ C.S) {E : Set I} (v : E ⊆ C.S)
    (nonlocal : ∀ i ∈ E, ∀ q ≤ p, ¬Local i (cone q) t) :
    Recovery.Essential (fun x => r.f (C.place p x)) (C.addr '' E) := by
  constructor
  · intro k
    obtain ⟨n,h⟩ := C.prefix_control p r u k
    exact ⟨n,fun x y e => h x y (fun _ _ => e _)⟩
  · rintro _ ⟨i,hi,rfl⟩ x n
    by_contra no
    obtain ⟨q,l,w⟩ := C.nearby p x n
    apply nonlocal i hi q l
    apply invariant_local r l
    intro a b ha hb e
    obtain ⟨y,ny,fy⟩ := w a ha
    obtain ⟨z,nz,fz⟩ := w b hb
    let d : Point := fun j => if j = C.addr i then z j else y j
    have dnear : Near n x d := by
      intro j hj
      unfold d
      split
      · exact nz _ hj
      · exact ny _ hj
    have dy : ∀ j, j ≠ C.addr i → y j = d j := fun _ ne => (if_neg ne).symm
    have db : ∀ j ∈ r.S, C.place p d j = b j := by
      intro j hj
      by_cases eq : j = i
      · subst j; simpa [place,d] using fz i (v hi)
      · have ne : C.addr j ≠ C.addr i := fun h => eq (C.inj (u hj) (v hi) h)
        have g : C.place p d j = C.place p y j := by simp [place,d,ne]
        exact g.trans ((fy j (u hj)).trans (e j eq))
    rw [← r.eq_of (x:=C.place p y) (y:=a) (fun j hj => fy j (u hj)),← r.eq_of db]
    exact by_contra fun ne => no ⟨y,d,ny,dnear,dy,ne⟩

theorem recover (r : RealRead p t) (s : RealRead q z)
    (u : r.S ⊆ C.S) (v : s.S ⊆ C.S)
    (nonlocal : ∀ i ∈ s.S, ∀ w ≤ p, ¬Local i (cone w) t) :
    ∃ w ≤ p, ∀ n, ∃ m, ∀ x y, w.In x → w.In y →
      Agree m (r.f x) (r.f y) → s.f x n = s.f y n := by
  obtain ⟨T,hT,g⟩ := (C.essential r u v nonlocal).recover
  let F (i) : Tree := ⟨T i,hT i⟩
  refine ⟨C.restrict p F,C.sub p F,fun n => ?_⟩
  obtain ⟨k,e⟩ := C.controls p v (s.dep n)
  have bound (j : Nat) : ∃ m, j ∈ C.addr '' s.S → ∀ x y : Point,
      (∀ i, T i (x i)) → (∀ i, T i (y i)) →
      Agree m (r.f (C.place p x)) (r.f (C.place p y)) → Agree k (x j) (y j) := by
    by_cases h : j ∈ C.addr '' s.S
    · obtain ⟨m,hm⟩ := g j h k
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun a => (h a).elim⟩
  choose d hd using bound
  obtain ⟨m,w⟩ := prefix_bound d k
  refine ⟨m,fun x y hx hy a => ?_⟩
  obtain ⟨x',tx,bx⟩ := C.lift hx
  obtain ⟨y',ty,by'⟩ := C.lift hy
  rw [← r.eq_of (x:=C.place p x') (y:=x) (fun j hj => bx j (u hj)),
      ← r.eq_of (x:=C.place p y') (y:=y) (fun j hj => by' j (u hj))] at a
  rw [← s.eq_of (x:=C.place p x') (y:=x) (fun j hj => bx j (v hj)),
      ← s.eq_of (x:=C.place p y') (y:=y) (fun j hj => by' j (v hj))]
  exact e x' y' (fun i hi b => hd _ ⟨i,hi,rfl⟩ _ _ tx ty (a.down (w _ b)))

end Chart

namespace Cond

theorem recover_table {I : Type} {p q : Cond I} {t z : Name I}
    (r : RealRead p t) (s : RealRead q z) (l : p ≤ q)
    (nonlocal : ∀ i ∈ s.S, ∀ w ≤ p, ¬Local i (cone w) t) :
    ∃ w ≤ p, CanRead (cone w) z t := by
  obtain ⟨C,e⟩ := Chart.useSet _ (r.ct.union s.ct)
  obtain ⟨w,k,h⟩ := C.recover r s (by rw [e]; exact Set.subset_union_left)
    (by rw [e]; exact Set.subset_union_right) nonlocal
  refine ⟨w,k,fun n => ?_⟩
  obtain ⟨m,g⟩ := h n
  refine ⟨m,fun o => ?_⟩
  have uniform : ∃ b, ∀ x, w.In x → Agree m (r.f x) o → s.f x n = b := by
    by_cases u : ∃ y, w.In y ∧ Agree m (r.f y) o
    · obtain ⟨y,hy,a⟩ := u
      exact ⟨s.f y n,fun x hx t => g x y hx hy (t.trans a.symm)⟩
    · exact ⟨false,fun x hx a => (u ⟨x,hx,a⟩).elim⟩
  obtain ⟨b,hb⟩ := uniform
  refine ⟨b,cone_le ?_⟩
  intro d hd
  have y := reflects_cones (hd.trans inf_le_left)
  have a := (r.force_prefix (y.trans k)).mp (hd.trans inf_le_right)
  exact (s.force_bit ((y.trans k).trans l) _ _).mpr fun x hx => hb x (hx.mono y) (a x hx)

/-- The first of the two reductions witnessing failure. -/
theorem first_part {p : Cond Idx} (F : Pattern (cone p) Blocks.Label) (z : Name Idx) :
    ∃ q ≤ p, ∃ s, CanRead (cone q) z (F.b s) := by
  obtain ⟨a,l,⟨s⟩⟩ := real_read p z
  obtain ⟨f,g⟩ := Blocks.all_blocks F s.S s.ct
  obtain ⟨b,k,⟨r⟩⟩ := real_read a (F.b f)
  obtain ⟨q,m,t⟩ := recover_table r s k (fun i hi w z => g i hi w ((z.trans k).trans l))
  exact ⟨q,(m.trans k).trans l,f,t⟩

end Cond
end Sacks
