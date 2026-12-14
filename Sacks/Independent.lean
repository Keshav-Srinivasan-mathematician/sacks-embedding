import Sacks.Reading

/-! Omitting one coordinate. This gives a Boolean-valued version of
the intermediate-model argument, working entirely with conditions. -/

set_option autoImplicit false
noncomputable section
namespace Sacks.Cond

open Classical

abbrev BA (I : Type) := RO (Cond I)
abbrev Name (I : Type) := RealB (BA I)

variable {I : Type} {i : I} {a b : BA I} {p q r : Cond I} {x y : Name I}

theorem reflects_cones (h : cone q ≤ cone p) : q ≤ p := by
  intro i z hz
  by_contra no
  obtain ⟨n,u⟩ := (p i).property.closed z no
  let T := (q i).cut z hz n
  have l : q.single i T ≤ q := single_le (fun _ h => h.1)
  obtain ⟨r,g,t⟩ := cone_below ((cone_mono l).trans h)
  have v := t i (r i).mem
  rw [single_at] at v
  exact u _ v.2 (g i (r i).mem)

def Free (i : I) (a : BA I) : Prop :=
  ∀ p : Cond I, cone p ≤ a → ∀ T, cone (p.single i T) ≤ a

def Omits (i : I) (x : Name I) : Prop := ∀ k, Free i (x k)

def Local (i : I) (c : BA I) (x : Name I) : Prop :=
  ∃ y, Omits i y ∧ c ≤ (x ≈ᵣ y)

theorem paste_le {T : Tree} (l : r ≤ p.single i T) {S : Tree} (h : S ≤ p i) :
    r.single i S ≤ p := by
  intro j
  by_cases e : j = i
  · subst j; rw [single_at]; exact h
  · rw [single_other e]
    simpa only [single_other e] using l j

namespace Free

theorem basic (p : Cond I) (h : p i = Tree.full) : Free i (cone p) := by
  intro q g T
  apply cone_mono
  intro j
  by_cases e : j = i
  · subst j; rw [h]; exact Tree.le_full _
  · rw [single_other e]; exact reflects_cones g j

theorem inf (h : Free i a) (g : Free i b) : Free i (a ⊓ b) :=
  fun p u T => le_inf (h p (u.trans inf_le_left) T) (g p (u.trans inf_le_right) T)

theorem neg (h : Free i a) : Free i aᶜ := by
  intro p u T
  apply cone_not
  intro r l v
  exact impossible (cone_ne _) (h _ v (p i)) ((cone_mono (paste_le l le_rfl)).trans u)

theorem sup (h : Free i a) (g : Free i b) : Free i (a ⊔ b) := by
  simpa using (h.neg.inf g.neg).neg

theorem iff (h : Free i a) (g : Free i b) : Free i (a ↔ᵇ b) :=
  (h.neg.sup g).inf (g.neg.sup h)

theorem bit (h : Free i a) (u : Bool) : Free i (lit a u) := by
  cases u; exact h.neg; exact h

theorem all {J : Sort*} {f : J → BA I} (h : ∀ j, Free i (f j)) : Free i (⨅ j, f j) :=
  fun p u T => le_iInf fun j => h j p (le_iInf_iff.mp u j) T

theorem ex {J : Sort*} {f : J → BA I} (h : ∀ j, Free i (f j)) : Free i (⨆ j, f j) := by
  rw [← compl_compl (⨆ j, f j),compl_iSup]
  exact (all fun j => (h j).neg).neg

end Free

theorem Omits.hit (h : Omits i y) (e n : Nat) (b : Bool) : Free i (Sacks.hit e y n b) :=
  Free.ex fun _ => Free.ex fun _ => Free.ex fun _ => Free.all fun _ => (h _).bit _

theorem Omits.red (h : Omits i x) (g : Omits i y) : Free i (x ≤ᵀᵇ y) :=
  Free.ex fun e => Free.all fun n => Free.all fun b =>
    ((h n).bit b).iff (g.hit e n b)

theorem local_computed (g : Omits i y) {e : Nat} (h : a ≤ computes e x y) : Local i a x :=
  ⟨fun n => hit e y n true,fun n => g.hit e n true,
    same_iff.mpr fun n => computes_iff.mp h n true⟩

theorem coord_not_local (i : I) (p : Cond I) : ¬Local i (cone p) (coord i) := by
  rintro ⟨v,hv,t⟩
  let n := (p i).fork
  obtain ⟨q,l,b,g⟩ := cone_bit (v n) p
  let T := (p i).child (!b)
  have k : q.single i T ≤ p := by
    intro j
    by_cases e : j = i
    · subst j; rw [single_at]; exact Tree.child_le .. 
    · rw [single_other e]; exact l j
  have h := (bit_same ((cone_mono k).trans t) n b).mpr ((hv n).bit b _ g T)
  have u := (coord_bit ..).mp h
  rw [single_at] at u
  have e : T.branch n = !b := T.mem.2
  exact Bool.not_eq_not.mpr rfl (by rw [← e]; exact (u _ T.mem).symm)

def proj (i : I) (p : Cond I) (a : BA I) : BA I :=
  ⨆ q : Cond I, ⨆ (_ : q ≤ p), ⨆ (_ : cone q ≤ a), cone (q.single i Tree.full)

theorem proj_free (i : I) (p : Cond I) (a : BA I) : Free i (proj i p a) :=
  Free.ex fun _ => Free.ex fun _ => Free.ex fun _ => Free.basic _ (single_at ..)

theorem invariant_local (R : RealRead p x) (l : q ≤ p)
    (same : ∀ y z, q.In y → q.In z → (∀ j, j ≠ i → y j = z j) → R.f y = R.f z) :
    Local i (cone q) x := by
  refine ⟨fun n => proj i q (x n),fun _ => proj_free _ _ _,le_iInf fun n => cone_equiv ?_⟩
  intro r k
  constructor
  · intro h
    refine le_iSup_of_le r (le_iSup_of_le k (le_iSup_of_le h (cone_mono ?_)))
    intro j
    by_cases e : j = i
    · subst j; rw [single_at]; exact Tree.le_full _
    · rw [single_other e]
  · intro h
    apply cone_force
    intro t d
    obtain ⟨b,lb,v,w⟩ := cone_pick ((cone_mono d).trans h)
    obtain ⟨c,lc,e,u⟩ := cone_pick w
    obtain ⟨a,la,g,hg⟩ := cone_pick u
    have m := reflects_cones hg
    have a_le := la.trans (lc.trans lb)
    have aq := (a_le.trans d).trans k
    refine ⟨a,a_le,(R.force_bit (aq.trans l) n true).mpr ?_⟩
    intro y hy
    let z : World I := fun j => if j = i then v.point j else y j
    have hz : v.In z := by
      intro j
      by_cases t : j = i
      · simp only [z,if_pos t]; exact v.inside j
      · have f := m j (hy j)
        rw [single_other t] at f
        simpa only [z,if_neg t] using f
    rw [same y z (hy.mono aq) (hz.mono e) (fun j t => (if_neg t).symm)]
    exact (R.force_bit (e.trans l) n true).mp g z hz

end Sacks.Cond
