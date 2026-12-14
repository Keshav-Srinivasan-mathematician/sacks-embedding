import Flypitch4.Bvm
import Sacks.Programs

/-!
Elementary forcing calculus and the Boolean-valued version of the
finite-transcript definition. All Boolean algebras here are small.
-/
set_option autoImplicit false

namespace Sacks

abbrev RealB (B : Type) := Nat → B

variable {B : Type} [CompleteBooleanAlgebra B] {p q r a b c : B}

def implies (a b : B) : B := imp a b
def equivB (a b : B) : B := implies a b ⊓ implies b a
infixr:52 " ⇒ᵇ " => implies
infix:51 " ↔ᵇ " => equivB

theorem imp_iff : p ≤ (a ⇒ᵇ b) ↔ p ⊓ a ≤ b := deduction.symm

theorem iff_iff : p ≤ (a ↔ᵇ b) ↔ ∀ q ≤ p, (q ≤ a ↔ q ≤ b) := by
  rw [equivB,le_inf_iff,imp_iff,imp_iff]
  constructor
  · rintro ⟨h,k⟩ t ht
    exact ⟨fun u => (le_inf ht u).trans h,fun u => (le_inf ht u).trans k⟩
  · intro h
    exact ⟨(h _ inf_le_left).mp inf_le_right,(h _ inf_le_left).mpr inf_le_right⟩

theorem mpB (h : p ≤ (a ⇒ᵇ b)) (g : p ≤ a) : p ≤ b :=
  (le_inf le_rfl g).trans (imp_iff.mp h)

theorem eqB_of_eq (h : a = b) : p ≤ (a ↔ᵇ b) :=
  iff_iff.mpr (by subst b; exact fun _ _ => Iff.rfl)

theorem ba_ext (h : ∀ p, p ≤ a ↔ p ≤ b) : a = b :=
  le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem notB : p ≤ aᶜ ↔ p ⊓ a = ⊥ :=
  le_compl_iff_disjoint_right.trans disjoint_iff

theorem impossible (pn : p ≠ ⊥) (u : p ≤ a) (v : p ≤ aᶜ) : False :=
  pn (by simpa [inf_eq_left.mpr u] using notB.mp v)

theorem subzero (pn : p ≠ ⊥) (h : p ≤ q) : q ≠ ⊥ :=
  fun e => pn (bot_unique (h.trans (le_of_eq e)))

theorem oppB (h : ¬p ≤ a) : p ⊓ aᶜ ≠ ⊥ :=
  fun hz => h (by simpa using (notB.mpr hz))

theorem notB_intro (h : ∀ q ≤ p, q ≠ ⊥ → q ≤ a → False) : p ≤ aᶜ :=
  notB.mpr (by by_contra bad; exact h _ inf_le_left bad inf_le_right)

theorem force_intro (h : ∀ q ≤ p, q ≠ ⊥ → q ≤ aᶜ → False) : p ≤ a := by
  by_contra v
  exact h _ inf_le_left (oppB v) inf_le_right

theorem force_dense
    (h : ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ a) : p ≤ a := by
  apply force_intro
  intro q hq qn v
  obtain ⟨r,hr,rn,u⟩ := h q hq qn
  exact impossible rn u (hr.trans v)

theorem caseB (a : B) (pn : p ≠ ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ (q ≤ a ∨ q ≤ aᶜ) := by
  by_cases t : p ≤ a
  · exact ⟨p,le_rfl,pn,.inl t⟩
  · exact ⟨_,inf_le_left,oppB t,.inr inf_le_right⟩

theorem pickB {ι : Sort*} {f : ι → B} (pn : p ≠ ⊥) (h : p ≤ ⨆ i, f i) :
    ∃ i, ∃ q ≤ p, q ≠ ⊥ ∧ q ≤ f i := by
  by_contra! bad
  apply pn
  calc
    p = p ⊓ ⨆ i, f i := (inf_eq_left.mpr h).symm
    _ = _ := inf_iSup_eq p f
    _ = ⊥ := iSup_eq_bot.mpr fun i => by
      by_contra hn
      exact bad i _ inf_le_left hn inf_le_right

theorem splitB (pn : p ≠ ⊥) (h : p ≤ a ⊔ b) :
    ∃ q ≤ p, q ≠ ⊥ ∧ (q ≤ a ∨ q ≤ b) := by
  obtain ⟨q,l,qn,u|v⟩ := caseB a pn
  · exact ⟨q,l,qn,Or.inl u⟩
  · refine ⟨q,l,qn,Or.inr ?_⟩
    have h' : q ≤ (aᶜ ⇒ᵇ b) := by simpa [implies,imp] using l.trans h
    exact mpB h' v

theorem force_iSup {ι : Sort*} {f : ι → B}
    (h : ∀ q ≤ p, q ≠ ⊥ → ∃ i, ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ f i) :
    p ≤ ⨆ i, f i := by
  apply force_dense
  intro q hq qn
  obtain ⟨i,r,l,rn,v⟩ := h _ hq qn
  exact ⟨r,l,rn,le_iSup_of_le i v⟩

theorem imp_intro (h : ∀ q ≤ p, q ≠ ⊥ → q ≤ a → q ≤ b) : p ≤ (a ⇒ᵇ b) := by
  apply imp_iff.mpr
  apply force_intro
  intro q hq qn u
  exact impossible qn (h q (hq.trans inf_le_left) qn (hq.trans inf_le_right)) u

theorem iff_intro (h : ∀ q ≤ p, q ≠ ⊥ → (q ≤ a ↔ q ≤ b)) : p ≤ (a ↔ᵇ b) :=
  le_inf (imp_intro fun q l n => (h q l n).mp) (imp_intro fun q l n => (h q l n).mpr)

theorem iff_neg (h : p ≤ (a ↔ᵇ b)) : p ≤ (aᶜ ↔ᵇ bᶜ) := by
  apply iff_iff.mpr
  intro q hq
  constructor
  · exact fun u => notB_intro fun r l n y =>
      impossible n ((iff_iff.mp h r (l.trans hq)).mpr y) (l.trans u)
  · exact fun u => notB_intro fun r l n y =>
      impossible n ((iff_iff.mp h r (l.trans hq)).mp y) (l.trans u)

/-- Decide finitely many local questions by successive refinements. -/
theorem finite_refine {I : Type} [Finite I] (pn : p ≠ ⊥) (P : I → B → Prop)
    (down : ∀ i q r, r ≤ q → P i q → P i r)
    (step : ∀ i q, q ≤ p → q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ P i r) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∀ i, P i q := by
  classical
  have aux (s : Set I) (hs : s.Finite) : ∃ q ≤ p, q ≠ ⊥ ∧ ∀ i ∈ s, P i q := by
    induction s,hs using Set.Finite.induction_on with
    | empty => exact ⟨_,le_rfl,pn,by simp⟩
    | @insert i s _ _ ih =>
      obtain ⟨q,l,qn,u⟩ := ih
      obtain ⟨r,k,rn,v⟩ := step i q l qn
      exact ⟨r,k.trans l,rn,by
        rintro j hj
        rcases Set.mem_insert_iff.mp hj with rfl|g
        · exact v
        · exact down j q r k (u j g)⟩
  simpa using aux Set.univ (Set.finite_univ)

theorem antichain (P : B → Prop)
    (below : ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ P r) :
    ∃ A : Set B, A.Pairwise Disjoint ∧
      (∀ a ∈ A, a ≤ p ∧ a ≠ ⊥ ∧ P a) ∧ p ≤ ⨆ a : A, a.val := by
  let S : Set (Set B) := {A | A.Pairwise Disjoint ∧ ∀ a ∈ A, a ≤ p ∧ a ≠ ⊥ ∧ P a}
  have hz : ∃ A, Maximal (fun s => s ∈ S) A := by
    apply zorn_subset
    intro c sub chain
    refine ⟨⋃₀ c,⟨(Set.pairwise_sUnion chain.directedOn).mpr ?_,?_⟩,?_⟩
    · intro a ha
      exact (sub ha).1
    · intro a ha
      obtain ⟨s,hs,ha⟩ := Set.mem_sUnion.mp ha
      exact (sub hs).2 a ha
    · exact fun a ha => Set.subset_sUnion_of_mem ha
  obtain ⟨A,hA⟩ := hz
  refine ⟨A,hA.1.1,hA.1.2,?_⟩
  apply force_intro
  intro q l qn bad
  obtain ⟨r,k,rn,hr⟩ := below q l qn
  have d (a : B) (ha : a ∈ A) : Disjoint r a :=
    le_compl_iff_disjoint_right.mp ((k.trans bad).trans
      (compl_le_compl (le_iSup (fun a : A => a.val) ⟨a,ha⟩)))
  have ins : insert r A ∈ S :=
    ⟨Set.pairwise_insert.mpr ⟨hA.1.1,fun a ha _ => ⟨d a ha,(d a ha).symm⟩⟩,
      fun a hv => by
        rcases Set.mem_insert_iff.mp hv with rfl|g
        · exact ⟨k.trans l,rn,hr⟩
        · exact hA.1.2 a g⟩
  have e := hA.eq_of_le ins (Set.subset_insert r A)
  exact rn (disjoint_self.mp (d r (by rw [e]; simp)))

def lit (a : B) (b : Bool) : B := if b then a else aᶜ

@[simp] theorem lit_true : lit a true = a := rfl
@[simp] theorem lit_false : lit a false = aᶜ := rfl
@[simp] theorem lit_not (x : Bool) : lit a (!x) = (lit a x)ᶜ := by
  cases x <;> simp

theorem unique_bit {v w : Bool} (pn : p ≠ ⊥)
    (u : p ≤ lit a v) (z : p ≤ lit a w) : v = w := by
  cases v <;> cases w
  · rfl
  · exact (impossible pn z u).elim
  · exact (impossible pn u z).elim
  · rfl

theorem choose_bit (a : B) (pn : p ≠ ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ b, q ≤ lit a b := by
  obtain ⟨q,l,qn,u|v⟩ := caseB a pn
  · exact ⟨_,l,qn,true,u⟩
  · exact ⟨_,l,qn,false,v⟩

theorem lit_iff {u : Bool} (h : p ≤ (a ↔ᵇ b)) :
    p ≤ (lit a u ↔ᵇ lit b u) := by
  cases u
  · exact iff_neg h
  · exact h

def same (x y : RealB B) : B := ⨅ n, (x n ↔ᵇ y n)
infix:50 " ≈ᵣ " => same

variable {x y z : RealB B}

theorem same_iff : p ≤ (x ≈ᵣ y) ↔ ∀ n q, q ≤ p → (q ≤ x n ↔ q ≤ y n) := by
  simp only [same,le_iInf_iff,iff_iff]

theorem same_refl (x : RealB B) : p ≤ (x ≈ᵣ x) :=
  same_iff.mpr fun _ _ _ => Iff.rfl

theorem same_symm (h : p ≤ (x ≈ᵣ y)) : p ≤ (y ≈ᵣ x) :=
  same_iff.mpr fun n q l => (same_iff.mp h n q l).symm

theorem same_trans (h : p ≤ (x ≈ᵣ y)) (g : p ≤ (y ≈ᵣ z)) : p ≤ (x ≈ᵣ z) :=
  same_iff.mpr fun n q l => (same_iff.mp h n q l).trans (same_iff.mp g n q l)

theorem bit_same (h : p ≤ (x ≈ᵣ y)) (n : Nat) (u : Bool) :
    p ≤ lit (x n) u ↔ p ≤ lit (y n) u :=
  iff_iff.mp (lit_iff (u:=u) (le_iInf_iff.mp (show p ≤ ⨅ j, (x j ↔ᵇ y j) from h) n)) p le_rfl

theorem separate_bit (pn : p ≠ ⊥) (h : p ≤ (x ≈ᵣ y)ᶜ) :
    ∃ n, ∃ q ≤ p, q ≠ ⊥ ∧ ∃ b, q ≤ lit (x n) b ∧ q ≤ lit (y n) (!b) := by
  rw [same,compl_iInf] at h
  obtain ⟨n,q,l,qn,g⟩ := pickB pn h
  obtain ⟨r,k,rn,b,hr⟩ := choose_bit (x n) qn
  obtain ⟨s,j,sn,c,hs⟩ := choose_bit (y n) rn
  refine ⟨n,s,j.trans (k.trans l),sn,b,j.trans hr,?_⟩
  by_cases e : c = !b
  · exact e ▸ hs
  have eq : c = b := by cases b <;> cases c <;> simp_all only [Bool.not_false,Bool.not_true,not_true_eq_false]
  subst c
  apply (impossible sn _ (j.trans (k.trans g))).elim
  apply iff_intro
  intro t ht tn
  cases b
  · exact iff_of_false (fun v => impossible tn v (ht.trans (j.trans hr)))
      (fun v => impossible tn v (ht.trans hs))
  · exact iff_of_true (ht.trans (j.trans hr)) (ht.trans hs)

/-- Boolean name of a ground real. -/
def fixed (o : Bits) : RealB B := fun i => if o i then ⊤ else ⊥

@[simp] theorem fixed_bit {o : Bits} (n : Nat) : p ≤ lit ((fixed o : RealB B) n) (o n) := by
  cases e : o n <;> simp [fixed,e]

def matchW (y : RealB B) (w : Word) : B :=
  ⨅ i : Fin w.length, lit (y i) (fill w i)

theorem match_iff {w : Word} :
    p ≤ matchW y w ↔ ∀ i, i < w.length → p ≤ lit (y i) (fill w i) := by
  simp only [matchW,le_iInf_iff,Fin.forall_iff]

theorem match_start {o : Bits} {n : Nat} :
    p ≤ matchW y (start o n) ↔ ∀ i < n, p ≤ lit (y i) (o i) := by
  rw [match_iff,start_length]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [start_at o n i hi]

theorem match_decide (y : RealB B) (pn : p ≠ ⊥) (n : Nat) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ o : Bits, q ≤ matchW y (start o n) := by
  obtain ⟨q,l,qn,h⟩ := finite_refine pn
    (fun i : Fin n => fun a => ∃ b, a ≤ lit (y i) b)
    (fun _ _ _ le h => by obtain ⟨b,h⟩ := h; exact ⟨_,le.trans h⟩)
    (fun i _ _ pn => choose_bit (y i) pn)
  choose f hf using h
  refine ⟨_,l,qn,fun i => if hi : i < n then f ⟨i,hi⟩ else false,match_start.mpr ?_⟩
  intro i hi
  simp only [dif_pos hi]
  exact hf ⟨i,hi⟩

theorem match_of_same {w : Word} (h : p ≤ (x ≈ᵣ y)) (g : p ≤ matchW x w) :
    p ≤ matchW y w :=
  match_iff.mpr fun i hi => (bit_same h i _).mp (match_iff.mp g i hi)

theorem fixed_match {o : Bits} {w : Word} (n : p ≠ ⊥)
    (h : p ≤ matchW (fixed o) w) : start o w.length = w := by
  have a : Agree w.length o (fill w) :=
    fun i hi => unique_bit n (fixed_bit i) (match_iff.mp h i hi)
  rw [start_eq a,start_fill]

def hit (e : Nat) (y : RealB B) (n : Nat) (b : Bool) : B :=
  ⨆ w : Word, ⨆ k : Nat, ⨆ (_ : raw e n b w k = true), matchW y w

def computes (e : Nat) (x y : RealB B) : B :=
  ⨅ n : Nat, ⨅ b : Bool, (lit (x n) b ↔ᵇ hit e y n b)

def red (x y : RealB B) : B := ⨆ e, computes e x y
infix:50 " ≤ᵀᵇ " => red

theorem hit_of {e n k : Nat} {b : Bool} {w : Word}
    (h : raw e n b w k = true) (g : p ≤ matchW y w) : p ≤ hit e y n b :=
  le_iSup_of_le w (le_iSup_of_le k (le_iSup_of_le h g))

theorem pick_hit {e n : Nat} {b : Bool}
    (pn : p ≠ ⊥) (h : p ≤ hit e y n b) :
    ∃ w k, raw e n b w k = true ∧ ∃ q ≤ p, q ≠ ⊥ ∧ q ≤ matchW y w := by
  unfold hit at h
  obtain ⟨w,q,l,qn,g⟩ := pickB pn h
  obtain ⟨k,r,t,rn,v⟩ := pickB qn g
  obtain ⟨e',s,a,sn,b⟩ := pickB rn v
  exact ⟨_,_,e',_,a.trans (t.trans l),sn,b⟩

theorem hit_same {e n : Nat} {v : Bool} (g : p ≤ (x ≈ᵣ y))
    (h : p ≤ hit e x n v) : p ≤ hit e y n v := by
  apply force_dense
  intro q l qn
  obtain ⟨w,k,hk,r,t,rn,v⟩ := pick_hit qn (l.trans h)
  exact ⟨_,t,rn, hit_of hk (match_of_same (t.trans (l.trans g)) v)⟩

theorem computes_iff {e : Nat} :
    p ≤ computes e x y ↔
      ∀ n b q, q ≤ p → (q ≤ lit (x n) b ↔ q ≤ hit e y n b) := by
  simp only [computes,le_iInf_iff,iff_iff]

theorem computes_move {a b : RealB B} {e : Nat}
    (h : p ≤ computes e x y) (u : p ≤ (x ≈ᵣ a)) (v : p ≤ (y ≈ᵣ b)) :
    p ≤ computes e a b := by
  apply computes_iff.mpr
  intro n d q l
  rw [← bit_same (l.trans u),computes_iff.mp h n d q l]
  exact ⟨hit_same (l.trans v),hit_same (l.trans (same_symm v))⟩

theorem red_move {a b : RealB B}
    (h : p ≤ (x ≤ᵀᵇ y)) (u : p ≤ (x ≈ᵣ a)) (v : p ≤ (y ≈ᵣ b)) :
    p ≤ (a ≤ᵀᵇ b) := by
  unfold red at *
  apply force_dense
  intro q l qn
  obtain ⟨e,r,t,rn,g⟩ := pickB qn (l.trans h)
  exact ⟨_,t,rn,le_iSup_of_le e (computes_move g ((t.trans l).trans u) ((t.trans l).trans v))⟩

theorem computes_of (e : Nat)
    (sound : ∀ n b w k, raw e n b w k = true →
      ∀ q ≤ p, q ≠ ⊥ → q ≤ matchW y w → q ≤ lit (x n) b)
    (total : ∀ n q, q ≤ p → q ≠ ⊥ → ∃ b, ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ hit e y n b) :
    p ≤ computes e x y := by
  have correct (n b q) (l : q ≤ p) (v : q ≤ hit e y n b) : q ≤ lit (x n) b := by
    apply force_dense
    intro r k rn
    obtain ⟨w,i,hi,s,g,sn,hs⟩ := pick_hit rn (k.trans v)
    exact ⟨_,g,sn,sound n b w i hi _ (g.trans (k.trans l)) sn hs⟩
  apply computes_iff.mpr
  intro n b q l
  refine ⟨fun v => ?_,correct n b q l⟩
  apply force_dense
  intro r k rn
  obtain ⟨b',s,g,sn,hs⟩ := total n _ (k.trans l) rn
  have eq := unique_bit sn (g.trans (k.trans v)) (correct n b' s (g.trans (k.trans l)) hs)
  exact ⟨_,g,sn,eq.symm ▸ hs⟩

theorem red_of_PR {P : Ticket → Bool} (hp : Primrec P)
    (sound : ∀ n b w k, P (n,b,w,k) = true →
      ∀ q ≤ p, q ≠ ⊥ → q ≤ matchW y w → q ≤ lit (x n) b)
    (total : ∀ n q, q ≤ p → q ≠ ⊥ → ∃ b w k, P (n,b,w,k) = true ∧
      ∃ r ≤ q, r ≠ ⊥ ∧ r ≤ matchW y w) :
    p ≤ (x ≤ᵀᵇ y) := by
  obtain ⟨e,h⟩ := compile hp
  refine le_iSup_of_le e (computes_of e ?_ ?_)
  · intro n b w k hk
    obtain ⟨i,g⟩ := (h n b w).mp ⟨k,hk⟩
    exact sound n b w i g
  · intro n q l qn
    obtain ⟨b,w,k,hk,r,t,rn,v⟩ := total n q l qn
    obtain ⟨i,hi⟩ := (h n b w).mpr ⟨k,hk⟩
    exact ⟨b,r,t,rn,hit_of hi v⟩

theorem ground_red {u v : Bits} (h : TR u v) : p ≤ (fixed u ≤ᵀᵇ fixed v) := by
  obtain ⟨e,he⟩ := h
  refine le_iSup_of_le e (computes_of e ?_ ?_)
  · intro n b w k hw q _ qn hz
    have ec := fixed_match qn hz
    have eq := (he n b).mp ⟨w.length,k,by rw [ec]; exact hw⟩
    exact eq ▸ fixed_bit n
  · intro n q _ qn
    obtain ⟨l,k,hl⟩ := (he n _).mpr rfl
    exact ⟨_,q,le_rfl,qn,hit_of hl (match_start.mpr (fun i _ => fixed_bit i))⟩

theorem red_ground {u v : Bits} (pn : p ≠ ⊥) (h : p ≤ (fixed u ≤ᵀᵇ fixed v)) :
    TR u v := by
  unfold red at h
  obtain ⟨e,q,_,qn,g⟩ := pickB pn h
  refine ⟨e,fun n b => ?_⟩
  constructor
  · rintro ⟨l,k,hk⟩
    have h0 := (computes_iff.mp g n b q le_rfl).mpr
      (hit_of hk (match_start.mpr fun i _ => fixed_bit i))
    exact unique_bit qn (fixed_bit n) h0
  · intro eq
    have v := (computes_iff.mp g n b q le_rfl).mp (eq ▸ fixed_bit n)
    obtain ⟨w,k,hk,r,_,rn,hz⟩ := pick_hit qn v
    exact ⟨w.length,k,by rw [fixed_match rn hz]; exact hk⟩

def glue {I : Type} (a : I → B) (x : I → RealB B) : RealB B :=
  fun n => ⨆ i, a i ⊓ x i n

theorem glue_agrees {I : Type} {u : I → B} (f : I → RealB B)
    (consistent : ∀ i j, u i ⊓ u j ≤ (f i ≈ᵣ f j)) (i : I) :
    u i ≤ (glue u f ≈ᵣ f i) := by
  apply same_iff.mpr
  intro n q l
  refine ⟨fun h => ?_,fun h => le_iSup_of_le i (le_inf l h)⟩
  apply force_dense
  intro r t rn
  obtain ⟨j,s,a,sn,g⟩ := pickB rn (t.trans h)
  have eq := (le_inf (g.trans inf_le_left) ((a.trans t).trans l)).trans (consistent j i)
  exact ⟨_,a,sn,(same_iff.mp eq n s le_rfl).mp (g.trans inf_le_right)⟩

theorem mix_agrees {A : Set B} (ha : A.Pairwise Disjoint) (f : A → RealB B) (i : A) :
    i.val ≤ (glue Subtype.val f ≈ᵣ f i) := by
  refine glue_agrees f ?_ i
  intro j k
  by_cases e : j = k
  · subst k; exact same_refl _
  · rw [disjoint_iff.mp (ha j.property k.property (fun h => e (Subtype.ext h)))]
    exact bot_le

end Sacks
