import Sacks.Domain

/-!
Transport a partial order on an arbitrary set X along an injection into
the reals. The remaining reals become isolated. The arguments work in
every nontrivial complete Boolean algebra, including on proper restrictions.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Domain
open Fol bSet Syntax
open scoped Flypitch

variable {B : Type} [NontrivialCompleteBooleanAlgebra B]
variable {X R A : bSet B} {i j k : X.type} {x y z : RealB B} {p q : B}

theorem useX {f : X.type → B} (h : p ≤ atX X f) (u : p ≤ X.bval i) : p ≤ f i :=
  mpB (le_iInf_iff.mp h i) u

theorem introX {f : X.type → B} (h : ∀ i q, q ≤ p → q ≠ ⊥ → q ≤ X.bval i → q ≤ f i) :
    p ≤ atX X f := le_iInf fun i => imp_intro (h i)

theorem pair_move {s a b u v : bSet B} (h : p ≤ (a =ᴮ u)) (g : p ≤ (b =ᴮ v))
    (e : p ≤ (pair a b ∈ᴮ s)) : p ≤ (pair u v ∈ᴮ s) :=
  mem_congr (pair_congr h g) (by simp [bv_eq_refl]) e

theorem re (h : p ≤ order X R) (u : p ≤ X.bval i) : p ≤ E X R i i :=
  useX (f:=fun i => E X R i i) (h.trans inf_le_left) u
theorem anti (h : p ≤ order X R) (u : p ≤ X.bval i) (v : p ≤ X.bval j)
    (a : p ≤ E X R i j) (b : p ≤ E X R j i) : p ≤ EqX X i j :=
  mpB (useX (useX ((h.trans inf_le_right).trans inf_le_left) u) v) (le_inf a b)
theorem trans (h : p ≤ order X R) (u : p ≤ X.bval i) (v : p ≤ X.bval j) (w : p ≤ X.bval k)
    (a : p ≤ E X R i j) (b : p ≤ E X R j k) : p ≤ E X R i k :=
  mpB (useX (useX (useX ((h.trans inf_le_right).trans inf_le_right) u) v) w) (le_inf a b)

def label (X A : bSet B) (i : X.type) (x : RealB B) : B := X.bval i ⊓ Mark X A i x

theorem inject (h : p ≤ injection X A) (u : p ≤ label X A i x) (v : p ≤ label X A j y) :
    p ≤ EqX X i j ↔ p ≤ (x ≈ᵣ y) := by
  have e := useX (useX (h.trans inf_le_right) (u.trans inf_le_left)) (v.trans inf_le_left)
  exact iff_iff.mp (mpB (le_iInf_iff.mp (le_iInf_iff.mp e x) y)
    (le_inf (u.trans inf_le_right) (v.trans inf_le_right))) p le_rfl

theorem label_move (u : p ≤ label X A i x) (v : p ≤ (x ≈ᵣ y)) : p ≤ label X A i y :=
  le_inf (u.trans inf_le_left) (pair_move (by simp [bv_eq_refl])
    (by rw [real_eq]; exact v) (u.trans inf_le_right))

def padded (X R A : bSet B) (x y : RealB B) : B :=
  (x ≈ᵣ y) ⊔ ⨆ i, ⨆ j, label X A i x ⊓ (label X A j y ⊓ E X R i j)

theorem into (u : p ≤ label X A i x) (v : p ≤ label X A j y) (w : p ≤ E X R i j) :
    p ≤ padded X R A x y := le_sup_of_le_right
  (le_iSup_of_le i (le_iSup_of_le j (le_inf u (le_inf v w))))

theorem diagonal (X R A : bSet B) (e : p ≤ (x ≈ᵣ y)) : p ≤ padded X R A x y :=
  le_sup_of_le_left e

theorem cases_pad (n : p ≠ ⊥) (a : p ≤ padded X R A x y) :
    ∃ q ≤ p, q ≠ ⊥ ∧ (q ≤ (x ≈ᵣ y) ∨
      ∃ i j, q ≤ label X A i x ∧ q ≤ label X A j y ∧ q ≤ E X R i j) := by
  obtain ⟨r,t,rn,e|e⟩ := splitB n a
  · exact ⟨_,t,rn,.inl e⟩
  obtain ⟨i,s,w,sn,b⟩ := pickB rn e
  obtain ⟨j,q,z,qn,g⟩ := pickB sn b
  exact ⟨q,z.trans (w.trans t),qn,.inr ⟨i,j,g.trans inf_le_left,
    (g.trans inf_le_right).trans inf_le_left,(g.trans inf_le_right).trans inf_le_right⟩⟩

def pad (X R A : bSet B) : RelB B where
  val := padded X R A
  move := by
    intro p x y u v a b e
    apply force_dense
    intro q k n
    obtain ⟨r,l,rn,h|⟨i,j,g,t,d⟩⟩ := cases_pad n (k.trans e)
    · exact ⟨r,l,rn,diagonal _ _ _ (same_trans (same_trans ((l.trans k).trans (same_symm a)) h)
        ((l.trans k).trans b))⟩
    exact ⟨r,l,rn,into (label_move g ((l.trans k).trans a)) (label_move t ((l.trans k).trans b)) d⟩

theorem reflects (o : p ≤ order X R) (a : p ≤ injection X A)
    (u : p ≤ label X A i x) (v : p ≤ label X A j y)
    (h : p ≤ padded X R A x y) : p ≤ E X R i j := by
  apply force_dense
  intro q l n
  obtain ⟨r,t,rn,w⟩ := cases_pad n (l.trans h)
  have m := t.trans l
  refine ⟨_,t,rn,?_⟩
  rcases w with e|⟨b,c,hb,hc,g⟩
  · have eq := (inject (m.trans a) (m.trans u) (m.trans v)).mpr e
    exact pair_move (by simp [bv_eq_refl]) eq (m.trans (re o (u.trans inf_le_left)))
  · exact pair_move ((inject (m.trans a) hb (m.trans u)).mpr (same_refl _))
      ((inject (m.trans a) hc (m.trans v)).mpr (same_refl _)) g

theorem order_pad (o : p ≤ order X R) (a : p ≤ injection X A) :
    p ≤ isOrder (pad X R A) := by
  refine le_inf (le_inf (le_iInf fun _ => diagonal _ _ _ (same_refl _))
    (le_iInf fun x => le_iInf fun y => imp_intro fun q l _ h => ?_))
    (le_iInf fun x => le_iInf fun y => le_iInf fun z => imp_intro fun q l _ h => ?_)
  · apply force_dense
    intro r t rn
    obtain ⟨s,d,sn,e|⟨i,j,u,v,w⟩⟩ := cases_pad rn (t.trans (h.trans inf_le_left))
    · exact ⟨s,d,sn,e⟩
    have m := (d.trans t).trans l
    have g := reflects (m.trans o) (m.trans a) v u ((d.trans t).trans (h.trans inf_le_right))
    exact ⟨s,d,sn,(inject (m.trans a) u v).mp
      (anti (m.trans o) (u.trans inf_le_left) (v.trans inf_le_left) w g)⟩
  · apply force_dense
    intro r t rn
    obtain ⟨s,d,sn,e|⟨i,j,u,v,w⟩⟩ := cases_pad rn (t.trans (h.trans inf_le_left))
    · exact ⟨s,d,sn,(pad X R A).move (same_symm e) (same_refl _)
        ((d.trans t).trans (h.trans inf_le_right))⟩
    obtain ⟨b,k,bn,e|⟨i',j',u',v',w'⟩⟩ := cases_pad sn ((d.trans t).trans (h.trans inf_le_right))
    · exact ⟨b,k.trans d,bn,into (k.trans u) (label_move (k.trans v) e) (k.trans w)⟩
    have m := (k.trans d).trans (t.trans l)
    have eq := (inject (m.trans a) u' (k.trans v)).mpr (same_refl _)
    have g : b ≤ E X R j j' := pair_move eq (by simp [bv_eq_refl]) w'
    exact ⟨b,k.trans d,bn,into (k.trans u) v' (trans (m.trans o)
      (k.trans (u.trans inf_le_left)) (k.trans (v.trans inf_le_left)) (v'.trans inf_le_left)
      (k.trans w) g)⟩

/-- For each n, mix the possible labels of the n-th entry into one name.
Where the enumeration has no n-th value, the resulting name is irrelevant. -/
theorem labels_of_list {s : bSet B} (a : p ≤ injection X A)
    (e : p ≤ enumerates X R i s) :
    ∃ f : Nat → RealB B, ∀ n j x q, q ≤ p → q ≤ label X A j x → q ≤ Lists X s n j →
      q ≤ (x ≈ᵣ f n) := by
  let w (n : Nat) (z : X.type × RealB B) := p ⊓ (label X A z.1 z.2 ⊓ Lists X s n z.1)
  have ok (n) (b c : X.type × RealB B) : w n b ⊓ w n c ≤ (b.2 ≈ᵣ c.2) := by
    let r := w n b ⊓ w n c
    have l : r ≤ p := inf_le_left.trans inf_le_left
    have u : r ≤ label X A b.1 b.2 := inf_le_left.trans (inf_le_right.trans inf_le_left)
    have v : r ≤ label X A c.1 c.2 := inf_le_right.trans (inf_le_right.trans inf_le_left)
    apply (inject (l.trans a) u v).mp
    have d := le_iInf_iff.mp (l.trans (e.trans inf_le_right)) n
    exact mpB (useX (useX d (u.trans inf_le_left)) (v.trans inf_le_left))
      (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_right))
        (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  exact ⟨fun n => glue (w n) Prod.snd,fun n j x q l u v => same_symm
    ((show q ≤ w n (j,x) from le_inf l (le_inf u v)).trans (glue_agrees _ (ok n) _))⟩

theorem count_pad (a : p ≤ injection X A) (c : p ≤ count X R) :
    p ≤ locallyCountable (pad X R A) := by
  apply le_iInf
  intro x
  apply force_iSup
  intro q l n
  obtain ⟨b,k,bn,e|e⟩ := caseB (⨆ i, label X A i x) n
  · obtain ⟨i,r,t,rn,h⟩ := pickB bn e
    have m := t.trans (k.trans l)
    obtain ⟨s,d,g,dn,z⟩ := pickB rn (useX (m.trans c) (h.trans inf_le_left))
    obtain ⟨f,hf⟩ := labels_of_list ((g.trans m).trans a) z
    let F : Nat → RealB B := fun n => Nat.casesOn n x f
    refine ⟨pack F,d,g.trans (t.trans k),dn,le_iInf fun y => imp_intro fun u v _ w => ?_⟩
    apply force_iSup
    intro j jv jn
    obtain ⟨r',t',rn',b'|⟨i',k',u',v',w'⟩⟩ := cases_pad jn (jv.trans w)
    · exact ⟨0,r',t',rn',by rw [row_pack]; exact b'⟩
    have bsub := t'.trans (jv.trans v)
    have h' := (bsub.trans g).trans h
    have eq := (inject ((bsub.trans g).trans (m.trans a)) v' h').mpr (same_refl _)
    have w'' : r' ≤ E X R i' i := pair_move (by simp [bv_eq_refl]) eq w'
    have find := mpB (useX (bsub.trans (z.trans inf_le_left)) (u'.trans inf_le_left)) w''
    obtain ⟨n',r'',s',rn'',z'⟩ := pickB rn' find
    exact ⟨n'+1,_,s'.trans t',rn'',by rw [row_pack]; exact hf n' i' y _ (s'.trans bsub) (s'.trans u') z'⟩
  · refine ⟨pack (fun _ => x),b,k,bn,le_iInf fun y => imp_intro fun u v _ h => ?_⟩
    apply force_dense
    intro r t rn
    obtain ⟨s,g,sn,z|⟨i,j,_,w,_⟩⟩ := cases_pad rn (t.trans h)
    · exact ⟨s,g,sn,le_iSup_of_le 0 (by rw [row_pack]; exact z)⟩
    exact (impossible sn (le_iSup_of_le j w) ((g.trans (t.trans v)).trans e)).elim

end Sacks.Domain
