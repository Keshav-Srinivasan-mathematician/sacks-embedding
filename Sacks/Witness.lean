import Sacks.FrameMap

/-!
A forced computation supplies two different facts about ordinary points.
There are no wrong finite outputs anywhere. A correct output on a given
input can be witnessed after refining any condition. This avoids assuming
totality on the diagonal where two inputs have been identified.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Matching
open Classical Cond

variable {p q : P} {F : Pattern (cone p) Blocks.Label}

theorem freeze {D : Type} {A : Nat → D → B} {v : P} (r : Reading v A)
    {x : W} (h : q.In x) (n : Nat) :
    ∃ s ≤ q, s.In x ∧ ∀ y, s.In y → r.f y n = r.f x n := by
  obtain ⟨K,m,_,t⟩ := r.dep n
  refine ⟨_,narrow_le h K m,?_,fun y hy => t _ _ (narrowed hy).symm⟩
  intro i
  simp only [narrow,bounded]
  split
  · exact ⟨h i,Agree.refl _ _⟩
  · exact h i

theorem freeze_prefix {a : Name I} {v : P} (r : RealRead v a)
    {x : W} (h : q.In x) (n : Nat) :
    ∃ s ≤ q, s.In x ∧ ∀ y, s.In y → Agree n (r.f y) (r.f x) := by
  induction n with
  | zero => exact ⟨_,le_rfl,h,fun _ _ i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨s,l,u,e⟩ := ih
    obtain ⟨w,k,t,d⟩ := freeze r u n
    refine ⟨w,k.trans l,t,fun y hy i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · exact d y hy
    exact e y (hy.mono k) i lt

namespace Group
variable (g : Group F)

theorem sound (n : Nat) (x : W) (h : g.q.In x) (m t v : Nat)
    (run : simulate (g.br.f x) (g.ir.f x n) m t = some v) :
    ((g.a n).r.f x m).toNat = v := by
  obtain ⟨l,k,b,hk,rfl⟩ := sim_source _ _ _ _ _ run
  obtain ⟨a,y,u,e⟩ := freeze g.ir h n
  obtain ⟨s,z,w,d⟩ := freeze_prefix g.br u l
  have red := g.ir.sound n s (z.trans y) _ (fun i hi => e i (hi.mono z))
  have hit := hit_of hk ((g.br.force_prefix (z.trans y)).mpr d)
  have val := (computes_iff.mp red m b _ le_rfl).mpr hit
  exact congrArg Bool.toNat (((g.a n).r.force_bit ((z.trans y).trans (g.le n)) _ _).mp val _ w)

/-- Force some finite successful transcript and read it back at all points. -/
theorem halt (l : q ≤ g.q) (n m : Nat) {b : Bool}
    (h : cone q ≤ lit (F.x (g.a n).id m) b) :
    ∃ r ≤ q, ∃ t, ∀ x, r.In x → simulate (g.br.f x) (g.ir.f x n) m t = some b.toNat := by
  obtain ⟨u,y,_,e⟩ := freeze g.ir q.inside n
  have red := g.ir.sound _ _ (y.trans l) _ e
  have hit := (computes_iff.mp red m b _ le_rfl).mp ((cone_mono y).trans h)
  obtain ⟨w,k,hk,a,j,an,g'⟩ := pick_hit (cone_ne u) hit
  obtain ⟨r,z,t⟩ := cone_refine an j
  have sub := (z.trans y).trans l
  refine ⟨r,z.trans y,Nat.pair w.length k + 1,fun x hx => ?_⟩
  have match' : cone r ≤ matchW (F.b (seq g.a)) (start (fill w) w.length) := by
    rw [start_fill]; exact t.trans g'
  have word : start (g.br.f x) w.length = w :=
    (start_eq ((g.br.force_prefix sub).mp match' x hx)).trans (start_fill w)
  have ok : raw (g.ir.f x n) m b (start (g.br.f x) w.length) k = true := by
    rw [word,e x (hx.mono z)]
    exact hk
  obtain ⟨v,hv⟩ := sim_halts ok
  have out := g.sound _ _ (hx.mono sub) _ _ _ hv
  have bit := ((g.a n).r.force_bit (sub.trans (g.le n)) _ _).mp
    ((cone_mono (z.trans y)).trans h) _ hx
  rw [bit] at out
  rw [out]; exact hv

end Group

namespace Stage
variable (H : Stage F)

def oracle (x : Point) : Twelve := fun s b => (H.g (s,b)).br.f (H.C.place H.q x)
def index (x : Point) (s : Slot) (i : Nat) (b : Bool) :=
  (H.g (s,b)).ir.f (H.C.place H.q x) i
def bottom (x : Point) (s : Slot) (i : Nat) (b : Bool) (m : Nat) :=
  ((H.a (s,b) i).r.f (H.C.place H.q x) m).toNat

theorem brSub (c : Channel) : (H.g c).br.S ⊆ H.C.S :=
  fun _ u => H.all c (.inr (.inl u))
theorem irSub (c : Channel) : (H.g c).ir.S ⊆ H.C.S :=
  fun _ u => H.all c (.inr (.inr u))

theorem oracle_finite (s : Slot) (w : Nat) :
    ∃ n, ∀ x y, H.layout.localNear s n x y → ∀ b, Agree w (H.oracle x s b) (H.oracle y s b) := by
  choose k hk using fun b => H.C.prefix_control H.q (H.g (s,b)).br (H.brSub _) w
  obtain ⟨n,t⟩ := bounded_nat k
  refine ⟨n,fun x y e b => hk b x y ?_⟩
  intro j h u
  exact (e _ (H.active (s,b) (.inr (.inl h))) (lt_of_lt_of_le u (t b))).down (t b)

theorem index_finite (s : Slot) (i : Nat) :
    ∃ n, ∀ x y, H.layout.localNear s n x y → H.index x s i = H.index y s i := by
  choose k hk using fun b => H.C.controls H.q (H.irSub (s,b)) ((H.g (s,b)).ir.dep i)
  obtain ⟨n,t⟩ := bounded_nat k
  refine ⟨n,fun x y e => funext fun b => hk b x y ?_⟩
  intro j h u
  exact (e _ (H.active (s,b) (.inr (.inr h))) (lt_of_lt_of_le u (t b))).down (t b)

theorem transport (c : Channel) {x : Point} {y : W}
    (a : ∀ j ∈ H.C.S, H.C.place H.q x j = y j)
    {n m t v : Nat} (h : simulate ((H.g c).br.f y) ((H.g c).ir.f y n) m t = some v) :
    simulate (H.oracle x c.1 c.2) (H.index x c.1 n c.2) m t = some v := by
  have b := (H.g c).br.eq_of (x:=H.C.place H.q x) (y:=y) (fun j u => a j (H.brSub c u))
  have e := (H.g c).ir.eq_of (x:=H.C.place H.q x) (y:=y) (fun j u => a j (H.irSub c u))
  rw [← b,← e] at h
  exact h

theorem separated (s : Slot) (i : Nat) (x : Point) (n : Nat) :
    ∃ y m t a b, Near n x y ∧ m ≤ t ∧
      enumeration.run (H.oracle y s false) (H.index y s i false) m t = some a ∧
      enumeration.run (H.oracle y s true) (H.index y s i true) m t = some b ∧ a ≠ b := by
  obtain ⟨q,l,h⟩ := H.C.nearby H.q x n
  have ne : (H.a (s,false) i).id ≠ (H.a (s,true) i).id :=
    fun u => Bool.false_ne_true (Prod.mk.inj (H.D.uniq _ _ _ _ u).1).2
  have sep := (cone_mono (l.trans H.le)).trans (F.distinct _ _ ne)
  obtain ⟨m,u,v,un,b,a,d⟩ := separate_bit (cone_ne q) sep
  obtain ⟨r,z,w⟩ := cone_refine un v
  obtain ⟨r',j,g,t⟩ := (H.g (s,false)).halt ((z.trans l).trans (H.sub _)) i m (w.trans a)
  obtain ⟨r'',k,g',t'⟩ := (H.g (s,true)).halt (((j.trans z).trans l).trans (H.sub _)) i m
    ((cone_mono j).trans (w.trans d))
  obtain ⟨y,ny,pair⟩ := h r''.point (r''.inside.mono (k.trans (j.trans z)))
  exact ⟨y,m,max m (max g g'),b.toNat,(!b).toNat,ny,le_max_left ..,
    persistent _ _ _ _ _ _ ((le_max_left ..).trans (le_max_right ..))
      (H.transport (s,false) pair (t _ (r''.inside.mono k))),
    persistent _ _ _ _ _ _ ((le_max_right ..).trans (le_max_right ..))
      (H.transport (s,true) pair (t' _ r''.inside)),
    by cases b <;> decide⟩

def readings : Readings H.layout enumeration where
  oracle := H.oracle
  index := H.index
  bottom := H.bottom
  oracle_finite := H.oracle_finite
  index_finite := H.index_finite
  common s i x h := by
    funext m; unfold bottom
    rw [H.common s i x h]
  sound x s i b m t v run :=
    (H.g (s,b)).sound i _ ((H.C.inside H.q x).mono (H.sub _)) m t v run
  separated := H.separated

end Stage
end Sacks.Matching
