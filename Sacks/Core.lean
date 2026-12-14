import Std
set_option autoImplicit false

/-!
# A bounded decoder for the disagreement times

This file checks the part of the proof that coordinates three groups of
two pairs. It uses only Lean's standard library. The inputs to the decoder
are first-disagreement events at a given cutoff and stage.

The structure Arena below states exactly the hypotheses about finite
refinements used by the scheduling argument. It does not postulate any
particular sequence of times or the existence of a successful encoding.
-/


namespace Sacks
abbrev Slot := Fin 3 × Bool
abbrev Trace := Slot → Nat → Nat → Bool
abbrev Signal := Bool → Nat → Bool

def slot (n : Nat) (b : Bool) : Slot := (⟨n % 3, by omega⟩, b)

def signal (e : Trace) (n k : Nat) : Signal := fun b t => e (slot n b) k t

/-- Search only stages strictly after a previously read time.
In a tie this executable function returns false. Ties at the first
eligible time will be excluded in the proof. -/
def scan (a : Signal) (prev : Nat) : Nat → Option (Nat × Bool)
  | 0 => none
  | t+1 =>
    match scan a prev t with
    | some r => some r
    | none =>
      if prev < t+1 then
        if a false (t+1) then some (t+1, false)
        else if a true (t+1) then some (t+1, true)
        else none
      else none

/-- The two initial integers and a finite simulation bound are the
only numerical inputs besides the requested round count. -/
def play (e : Trace) (i j fuel : Nat) : Nat → Option (Nat × Nat × Bool)
  | 0 => some (i,j,false)
  | n+1 => do
    let (k,p,_) ← play e i j fuel n
    let (t,b) ← scan (signal e n k) p fuel
    return (p,t,b)

def readBit (e : Trace) (i j n fuel : Nat) : Option Bool := do
  let (_,_,b) ← play e i j fuel (n+1)
  return b

theorem stable_scan {a : Signal} {p i j : Nat} {r : Nat × Bool}
    (h : scan a p i = some r) (le : i ≤ j) :
    scan a p j = some r := by
  induction le with
  | refl => exact h
  | step _ ih => simp [scan, ih]

theorem empty_scan {a : Signal} {p h : Nat}
    (hz : ∀ t, p < t → t ≤ h → ∀ b, a b t = false) :
    scan a p h = none := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hh := ih (fun t hp ht => hz t hp (by omega))
    by_cases hl : p < h + 1
    · simp [scan, hh, hl, hz (h+1) hl (by omega)]
    · simp [scan, hh, hl]

theorem exists_scan {a : Signal} {p h N : Nat} {b : Bool}
    (hp : p ≤ h)
    (hz : ∀ t, p < t → t ≤ h → ∀ c, a c t = false)
    (other : ∀ t, p < t → t ≤ N → a (!b) t = false)
    (hit : ∃ t, h < t ∧ t ≤ N ∧ a b t = true) :
    ∃ t, h < t ∧ t ≤ N ∧ scan a p N = some (t,b) := by
  induction N with
  | zero => obtain ⟨t,ht,hu,_⟩ := hit; omega
  | succ N ih =>
    by_cases old : ∃ t, h < t ∧ t ≤ N ∧ a b t = true
    · obtain ⟨t,l,u,eq⟩ := ih (fun t h1 h2 => other t h1 (by omega)) old
      exact ⟨t, l, by omega, stable_scan eq (by omega)⟩
    · obtain ⟨t,ht,hu,ha⟩ := hit
      have heq : t = N+1 := by
        apply Classical.byContradiction
        intro hne
        exact old ⟨t, ht, by omega, ha⟩
      subst t
      have empty : scan a p N = none := by
        apply empty_scan
        intro t hpt hN c
        by_cases le : t ≤ h
        · exact hz t hpt le c
        by_cases ceq : c = b
        · subst c
          cases hh : a b t
          · rfl
          · exact False.elim (old ⟨t, by omega, hN, hh⟩)
        have hcb : c = !b := by cases c <;> cases b <;> simp_all
        rw [hcb]
        exact other t hpt (by omega)
      refine ⟨N+1, ht, by omega, ?_⟩
      have less : p < N+1 := by omega
      have oth := other (N+1) less (by omega)
      cases b <;> simp_all [scan]

-- The interval and gap hypotheses.

structure Window where
  lo : Nat
  hi : Nat

def Window.has (w : Window) (t : Nat) : Prop := w.lo ≤ t ∧ t ≤ w.hi

def Gap (e : Trace) (s : Slot) (k K M H N : Nat) : Prop :=
  ∀ c, k ≤ c → c ≤ K →
    (∀ t, M < t → t ≤ H → e s c t = false) ∧
    (∃ t, H < t ∧ t ≤ N ∧ e s c t = true)

/-- A condition carries a private part for each pair and may also
have common data. The relation 'push' preserves earlier choices.
'same' concerns just the indicated private part. -/
structure Frame (P X : Type) where
  mem : P → X → Prop
  trace : X → Trace
  push : P → P → Prop
  same : Slot → P → P → Prop
  grow : Nat → P → P → Prop
  reserve : P → Slot → Nat → Prop
  ready : P → Slot → Nat → Nat → Nat → Prop

variable {P X : Type}

def Frame.acts (F : Frame P X) (p q : P) (s : Slot) : Prop :=
  F.push p q ∧ ∀ t, t ≠ s → F.same t p q

def Frame.turn (F : Frame P X) (p q : P) (n : Nat) : Prop :=
  F.push p q ∧ ∀ m, m % 3 ≠ n % 3 → ∀ b, F.same (slot m b) p q

/-- The precise assumptions of the scheduling theorem. Quantifiers
in 'prepare' and 'finish' enforce when each numerical bound is known. -/
structure Arena (P X : Type) extends Frame P X where
  trans {p q r : P} : push p q → push q r → push p r
  subset {p q : P} : push p q → ∀ x, mem q x → mem p x
  same_trans {s : Slot} {p q r : P} : same s p q → same s q r → same s p r
  grow_left {n : Nat} {p q r : P} : push p q → grow n q r → grow n p r
  keep_res {s : Slot} {p q : P} {k : Nat} :
    push p q → same s p q → reserve p s k → reserve q s k
  keep_ready {s : Slot} {p q : P} {k K M : Nat} :
    push p q → same s p q → ready p s k K M → ready q s k K M
  select (p : P) (s : Slot) : ∃ k, reserve p s k
  prepare {p : P} {s : Slot} {k : Nat} :
    reserve p s k → ∀ K, k ≤ K →
      ∃ q M, toFrame.acts p q s ∧ ready q s k K M
  finish {p : P} {s : Slot} {k K M : Nat} :
    ready p s k K M → ∀ H, M ≤ H →
      ∃ q N, H < N ∧ toFrame.acts p q s ∧
        ∀ x, mem q x → Gap (trace x) s k K M H N
  split (p : P) (n : Nat) : ∃ q, toFrame.turn p q n ∧ grow n p q

namespace Arena
variable (A : Arena P X)

def Waiting (p : P) (n u : Nat) : Prop :=
  ∀ b, ∃ k, k ≤ u ∧ A.reserve p (slot n b) k

def Ready (p : P) (n : Nat) (w : Window) (m : Nat) : Prop :=
  ∀ b, ∃ k M, k ≤ w.lo ∧ M ≤ m ∧ A.ready p (slot n b) k w.hi M

theorem paired_turn {p q r : P} {n : Nat} {b c : Bool}
    (a : A.acts p q (slot n b)) (a' : A.acts q r (slot n c)) :
    A.turn p r n := by
  refine ⟨A.trans a.1 a'.1, ?_⟩
  intro m hm d
  have ne : ∀ b', slot m d ≠ slot n b' := by
    intro b' eq
    exact hm (congrArg (fun t : Slot => t.1.val) eq)
  exact A.same_trans (a.2 _ (ne _)) (a'.2 _ (ne _))

theorem transfer_wait {p q : P} {m n u : Nat}
    (a : A.turn p q n) (hm : m % 3 ≠ n % 3)
    (w : A.Waiting p m u) : A.Waiting q m u := by
  intro b
  obtain ⟨k,hk,h⟩ := w b
  exact ⟨k,hk,A.keep_res a.1 (a.2 m hm b) h⟩

theorem transfer_ready {p q : P} {m n u : Nat} {w : Window}
    (a : A.turn p q n) (hm : m % 3 ≠ n % 3)
    (r : A.Ready p m w u) : A.Ready q m w u := by
  intro b
  obtain ⟨k,M,hk,hM,h⟩ := r b
  exact ⟨k,M,hk,hM,A.keep_ready a.1 (a.2 m hm b) h⟩

theorem both_select (p : P) (n : Nat) : ∃ u, A.Waiting p n u := by
  obtain ⟨k,h⟩ := A.select p (slot n false)
  obtain ⟨l,g⟩ := A.select p (slot n true)
  refine ⟨max k l, ?_⟩
  intro b
  cases b
  · exact ⟨k, by omega, h⟩
  · exact ⟨l, by omega, g⟩

theorem both_prepare {p : P} {n : Nat} {w : Window}
    (wait : A.Waiting p n w.lo) (hw : w.lo ≤ w.hi) :
    ∃ q M, A.turn p q n ∧ A.Ready q n w M := by
  obtain ⟨k,hk,s⟩ := wait false
  obtain ⟨l,hl,t⟩ := wait true
  obtain ⟨q,m,a,f⟩ := A.prepare s w.hi (by omega)
  have t' := A.keep_res a.1 (a.2 _ (by simp [slot])) t
  obtain ⟨r,o,a',g⟩ := A.prepare t' w.hi (by omega)
  have f' := A.keep_ready a'.1 (a'.2 _ (by simp [slot])) f
  refine ⟨r,max m o,A.paired_turn a a',?_⟩
  intro b
  cases b
  · exact ⟨k,m,hk,by omega,f'⟩
  · exact ⟨l,o,hl,by omega,g⟩

-- A round works for all input times in the two promised intervals.

def Wins (e : Trace) (n : Nat) (b : Bool) (cut prev next : Window) : Prop :=
  ∀ k t, cut.has k → prev.has t →
    ∃ u, next.has u ∧ scan (signal e n k) t next.hi = some (u,b)

theorem both_finish {p : P} {n : Nat} {cut prev : Window}
    (r : A.Ready p n cut prev.lo) (hgood : prev.lo ≤ prev.hi)
    (b : Bool) (H : Nat) (hp : prev.hi ≤ H) :
    ∃ q N, H < N ∧ A.turn p q n ∧
      ∀ x, A.mem q x → Wins (A.trace x) n b cut prev ⟨H+1,N⟩ := by
  obtain ⟨k,M,hk,hM,r0⟩ := r b
  obtain ⟨l,L,hl,hL,r1⟩ := r (!b)
  obtain ⟨q,N,hN,a,yes⟩ := A.finish r0 H (by omega)
  have r1' := A.keep_ready a.1 (a.2 _ (by cases b <;> simp [slot])) r1
  obtain ⟨s,U,hU,a',no⟩ := A.finish r1' N (by omega)
  refine ⟨s,N,hN,A.paired_turn a a',?_⟩
  intro x hx c t hc ht
  obtain ⟨yc,yt⟩ := yes x (A.subset a'.1 x hx) c (Nat.le_trans hk hc.1) hc.2
  obtain ⟨nc,_⟩ := no x hx c (Nat.le_trans hl hc.1) hc.2
  have quiet : ∀ v, t < v → v ≤ H → ∀ side, signal (A.trace x) n c side v = false := by
    intro v hv vu side
    by_cases eq : side = b
    · subst side
      exact yc v (Nat.lt_of_le_of_lt (Nat.le_trans hM ht.1) hv) vu
    have eq' : side = !b := by cases side <;> cases b <;> simp_all
    rw [eq']
    exact nc v (Nat.lt_of_le_of_lt (Nat.le_trans hL ht.1) hv) (by omega)
  have quiet' : ∀ v, t < v → v ≤ N → signal (A.trace x) n c (!b) v = false :=
    fun v hv hu => nc v (Nat.lt_of_le_of_lt (Nat.le_trans hL ht.1) hv) hu
  obtain ⟨u,hu,hu',eq⟩ := exists_scan (Nat.le_trans ht.2 hp) quiet quiet' yt
  exact ⟨u,⟨hu,hu'⟩,eq⟩

structure Stage (P : Type) where
  pos : P
  cut : Window
  prev : Window

def Good (n : Nat) (s : Stage P) : Prop :=
  s.cut.lo ≤ s.cut.hi ∧ s.cut.hi < s.prev.lo ∧ s.prev.lo ≤ s.prev.hi ∧
  A.Ready s.pos n s.cut s.prev.lo ∧ A.Waiting s.pos (n+1) s.prev.lo

def Move (n : Nat) (b : Bool) (s r : Stage P) : Prop :=
  A.push s.pos r.pos ∧ A.grow n s.pos r.pos ∧
  r.cut = s.prev ∧ s.prev.hi < r.prev.lo ∧
  ∀ x, A.mem r.pos x → Wins (A.trace x) n b s.cut s.prev r.prev

theorem start (p : P) :
    ∃ s, A.Good 0 s ∧ A.push p s.pos := by
  obtain ⟨u,w⟩ := A.both_select p 0
  obtain ⟨q,m,a,r⟩ := A.both_prepare (w := ⟨u,u⟩) w (by simp)
  obtain ⟨l,wait⟩ := A.both_select q 1
  let t := u + m + l + 1
  refine ⟨⟨q,⟨u,u⟩,⟨t,t⟩⟩,⟨Nat.le_refl _,?_,Nat.le_refl _,?_,?_⟩,a.1⟩
  · show u < t
    unfold t
    omega
  · intro b
    obtain ⟨k,M,hk,hM,h⟩ := r b
    exact ⟨k,M,hk,show M ≤ t by unfold t; omega,h⟩
  · intro b
    obtain ⟨k,hk,h⟩ := wait b
    exact ⟨k,show k ≤ t by unfold t; omega,h⟩

-- One-round lookahead prepares the next pair of bounds.

theorem advance {n : Nat} {s : Stage P} (hs : A.Good n s) (b : Bool) :
    ∃ r, A.Good (n+1) r ∧ A.Move n b s r := by
  obtain ⟨_,_,pwell,a,w⟩ := hs
  obtain ⟨q,M,f,a1⟩ := A.both_prepare w pwell
  obtain ⟨l,w2⟩ := A.both_select q (n+2)
  have ac := A.transfer_ready f (by omega) a
  let H := max (max M l) s.prev.hi
  have hi : s.prev.hi ≤ H := by unfold H; omega
  obtain ⟨r,N,hN,g,win⟩ := A.both_finish ac pwell b H hi
  obtain ⟨u,h,how⟩ := A.split r n
  have a1' := A.transfer_ready g (by omega) a1
  have a1'' := A.transfer_ready h (by omega) a1'
  have w2' := A.transfer_wait g (by omega) w2
  have w2'' := A.transfer_wait h (by omega) w2'
  have hpre := A.trans f.1 g.1
  have before : s.prev.hi < H+1 := by omega
  refine ⟨⟨u,s.prev,⟨H+1,N⟩⟩,⟨pwell,before,hN,?_,?_⟩,
    ⟨A.trans hpre h.1,A.grow_left hpre how,rfl,before,?_⟩⟩
  · intro c
    obtain ⟨k,m,hk,hm,t⟩ := a1'' c
    exact ⟨k,m,hk,show m ≤ H+1 by unfold H; omega,t⟩
  · intro c
    obtain ⟨k,hk,t⟩ := w2'' c
    exact ⟨k,show k ≤ H+1 by unfold H; omega,t⟩
  · intro x hx
    exact win x (A.subset h.1 x hx)

theorem chain (p : P) (d : Nat → Bool) :
    ∃ s : Nat → Stage P, A.push p (s 0).pos ∧
      (∀ n, A.Good n (s n)) ∧ (∀ n, A.Move n (d n) (s n) (s (n+1))) := by
  obtain ⟨a,ha,pa⟩ := A.start p
  let Y := fun n : Nat => {s // A.Good n s}
  let step : (n : Nat) → Y n → Y (n+1) := fun n s =>
    ⟨Classical.choose (A.advance s.property (d n)),
      (Classical.choose_spec (A.advance s.property (d n))).1⟩
  let seq : (n : Nat) → Y n := Nat.rec (motive := Y) ⟨a,ha⟩ step
  refine ⟨fun n => (seq n).val,pa,fun n => (seq n).property,?_⟩
  intro n
  exact (Classical.choose_spec (A.advance (seq n).property (d n))).2

theorem valid_play {s : Nat → Stage P} {d : Nat → Bool}
    (good : ∀ n, A.Good n (s n))
    (move : ∀ n, A.Move n (d n) (s n) (s (n+1)))
    {x : X} (mem : ∀ n, A.mem (s n).pos x) (fuel n : Nat)
    (enough : (s n).prev.hi ≤ fuel) :
    ∃ k t b, (s n).cut.has k ∧ (s n).prev.has t ∧
      play (A.trace x) (s 0).cut.lo (s 0).prev.lo fuel n = some (k,t,b) ∧
      (∀ j, n = j+1 → b = d j) := by
  induction n with
  | zero =>
    obtain ⟨hw,_,hp,_⟩ := good 0
    exact ⟨_,_,false,⟨Nat.le_refl _,hw⟩,⟨Nat.le_refl _,hp⟩,rfl,by omega⟩
  | succ n ih =>
    obtain ⟨_,_,cutEq,prevLt,win⟩ := move n
    have prevWell := (good (n+1)).2.2.1
    obtain ⟨k,t,b,hk,ht,eq,_⟩ := ih (by omega)
    obtain ⟨u,hu,read⟩ := win x (mem (n+1)) k t hk ht
    have read' := stable_scan read enough
    refine ⟨t,u,d n,cutEq.symm ▸ ht,hu,?_,?_⟩
    · simp [play, eq, read']
    · intro j h
      have hj : n = j := by omega
      rw [hj]

-- The search does not depend on an upper bound for its running time.

theorem stable_play {e : Trace} {i j f g n : Nat} {r : Nat × Nat × Bool}
    (h : play e i j f n = some r) (le : f ≤ g) :
    play e i j g n = some r := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    cases eq : play e i j f n with
    | none => simp [play,eq] at h
    | some z =>
      obtain ⟨k,t,b⟩ := z
      have eq' := ih eq
      cases ea : scan (signal e n k) t f with
      | none => simp [play,eq,ea] at h
      | some ans =>
        have ea' := stable_scan ea le
        simp [play,eq,ea] at h
        simp [play,eq',ea',h]

theorem stable_bit {e : Trace} {i j n f g : Nat} {b : Bool}
    (h : readBit e i j n f = some b) (le : f ≤ g) :
    readBit e i j n g = some b := by
  cases he : play e i j f (n+1) with
  | none => simp [readBit,he] at h
  | some z =>
    have he' := stable_play he le
    simp [readBit,he] at h
    simp [readBit,he',h]

/-- A single fusion sequence and a single pair of initial integers work
for all points in the intersection. There is a common bound on fuel
for each bit, and no amount of fuel gives a wrong answer. -/
theorem encode (p : P) (d : Nat → Bool) :
    ∃ (v : Nat → P) (i j : Nat) (bound : Nat → Nat), i < j ∧
      (∀ n, A.push (v n) (v (n+1)) ∧ A.grow n (v n) (v (n+1))) ∧
      ∀ x, (∀ n, A.mem (v n) x) → A.mem p x ∧ ∀ n,
        readBit (A.trace x) i j n (bound n) = some (d n) ∧
        (∀ g b, readBit (A.trace x) i j n g = some b → b = d n) := by
  obtain ⟨s,hp,good,move⟩ := A.chain p d
  have h0 := good 0
  refine ⟨fun n => (s n).pos,(s 0).cut.lo,(s 0).prev.lo,
    fun n => (s (n+1)).prev.hi,
    Nat.lt_of_le_of_lt h0.1 h0.2.1,fun n => ⟨(move n).1,(move n).2.1⟩,?_⟩
  intro x inc
  refine ⟨A.subset hp x (inc 0),?_⟩
  intro n
  let f := (s (n+1)).prev.hi
  obtain ⟨k,t,b,_,_,eq,db⟩ := A.valid_play good move inc f (n+1) (Nat.le_refl _)
  have first : readBit (A.trace x) (s 0).cut.lo (s 0).prev.lo n f = some (d n) := by
    simp [readBit,eq,db n rfl]
  refine ⟨first,?_⟩
  intro g c hr
  have a := stable_bit first (Nat.le_max_left f g)
  have b' := stable_bit hr (Nat.le_max_right f g)
  exact Option.some.inj (b'.symm.trans a)

end Arena
end Sacks

/-!
# Finite refinements and perfect products

Number the countably many Cantor coordinates by natural numbers. A
front is a nonempty clopen set with a protected prefix length; the
leaves are the prefixes of that length that occur in the clopen set.
The construction keeps these prefixes, and at a split protects a
longer prefix on each affected coordinate.
-/


namespace Sacks
abbrev Bits := Nat → Bool
abbrev Point := Nat → Bits

def Agree (n : Nat) (x y : Bits) : Prop := ∀ i, i < n → x i = y i

namespace Agree
variable {n m : Nat} {x y z : Bits}
theorem refl (x : Bits) (n : Nat) : Agree n x x := fun _ _ => rfl
theorem symm (h : Agree n x y) : Agree n y x := fun i hi => (h i hi).symm
theorem trans (h : Agree n x y) (g : Agree n y z) : Agree n x z :=
  fun i hi => (h i hi).trans (g i hi)
theorem down (h : Agree n x y) (l : m ≤ n) : Agree m x y :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi l)
end Agree

/-- Nonempty, closed, with no isolated points, in prefix language. -/
structure Perfect (S : Bits → Prop) : Prop where
  nonempty : ∃ x, S x
  closed : ∀ x, ¬ S x → ∃ n, ∀ y, Agree n x y → ¬ S y
  split : ∀ x, S x → ∀ n, ∃ y, S y ∧ Agree n x y ∧ x ≠ y

structure Front where
  h : Nat
  depth : Nat
  ok : Bits → Prop
  nonempty : ∃ x, ok x
  clopen : ∀ x y, ok x → Agree depth x y → ok y

namespace Front

def full : Front where
  h := 0
  depth := 0
  ok := fun _ => True
  nonempty := ⟨fun _ => false, trivial⟩
  clopen := fun _ _ _ _ => trivial

structure Push (p q : Front) : Prop where
  len : p.h ≤ q.h
  sub : ∀ x, q.ok x → p.ok x
  keep : ∀ x, p.ok x → ∃ y, q.ok y ∧ Agree p.h x y

theorem Push.refl (p : Front) : Push p p :=
  ⟨Nat.le_refl _, fun _ h => h, fun x h => ⟨x,h,Agree.refl _ _⟩⟩

theorem Push.trans {p q r : Front} (a : Push p q) (b : Push q r) : Push p r := by
  refine ⟨Nat.le_trans a.len b.len,fun x h => a.sub x (b.sub x h),?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := a.keep x hx
  obtain ⟨z,hz,f⟩ := b.keep y hy
  exact ⟨z,hz,e.trans (f.down a.len)⟩

/-- Narrow only the leaf through 'a'. -/
def lock (p : Front) (a : Bits) (ha : p.ok a) (n : Nat) : Front where
  h := p.h
  depth := max p.depth (max p.h n)
  ok := fun y => p.ok y ∧ (Agree p.h a y → Agree n a y)
  nonempty := ⟨a,ha,fun _ => Agree.refl a n⟩
  clopen := by
    intro x y hx e
    exact ⟨p.clopen x y hx.1 (e.down (by omega)),fun f =>
      (hx.2 (f.trans (e.symm.down (by omega)))).trans (e.down (by omega))⟩

theorem lock_push (p : Front) (a : Bits) (ha : p.ok a) (n : Nat) :
    Push p (p.lock a ha n) := by
  refine ⟨Nat.le_refl _,fun _ h => h.1,?_⟩
  intro x hx
  by_cases e : Agree p.h a x
  · exact ⟨a,⟨ha,fun _ => Agree.refl a n⟩,e.symm⟩
  · exact ⟨x,⟨hx,fun f => False.elim (e f)⟩,Agree.refl x p.h⟩

def divide (p : Front) (n : Nat) : Front :=
  {p with h := max (max p.h p.depth) n + 1}

theorem divide_push (p : Front) (n : Nat) : Push p (p.divide n) :=
  ⟨by simp [divide]; omega,fun _ h => h,fun x h => ⟨x,h,Agree.refl _ _⟩⟩

/-- Two incompatible later leaves remain above every represented old one. -/
def Grows (p q : Front) (n : Nat) : Prop :=
  n < q.h ∧ ∀ x, q.ok x → ∃ y, q.ok y ∧ Agree p.h x y ∧ ¬ Agree q.h x y

theorem Grows.left {p q r : Front} {n : Nat} (pq : Push p q)
    (qr : Grows q r n) : Grows p r n := by
  refine ⟨qr.1,?_⟩
  intro x hx
  obtain ⟨y,hy,e,d⟩ := qr.2 x hx
  exact ⟨y,hy,e.down pq.len,d⟩

theorem divide_grows (p : Front) (n : Nat) : Grows p (p.divide n) n := by
  let k := max (max p.h p.depth) n
  refine ⟨show n < k+1 by unfold k; omega,?_⟩
  intro x hx
  let y := fun i => if i = k then !(x i) else x i
  have agr : Agree k x y := by
    intro i hi
    simp [y,Nat.ne_of_lt hi]
  have ok := p.clopen x y hx (agr.down (by unfold k; omega))
  refine ⟨y,ok,agr.down (by unfold k; omega),?_⟩
  intro h
  have f := h k (Nat.lt_succ_self _)
  cases e : x k <;> simp [y,e] at f

end Front

/-- A finite product restriction with trivial fronts outside its bound. -/
structure Box where
  atC : Nat → Front
  bound : Nat
  away : ∀ c, bound ≤ c → atC c = Front.full

namespace Box

def full : Box := ⟨fun _ => Front.full,0,fun _ _ => rfl⟩
def mem (p : Box) (x : Point) : Prop := ∀ c, (p.atC c).ok (x c)
def Push (p q : Box) : Prop := ∀ c, (p.atC c).Push (q.atC c)
theorem Push.refl (p : Box) : p.Push p := fun _ => Front.Push.refl _
theorem Push.trans {p q r : Box} (a : p.Push q) (b : q.Push r) :
    p.Push r := fun c => (a c).trans (b c)
theorem Push.sub {p q : Box} (a : p.Push q) (x : Point) (hx : q.mem x) :
    p.mem x := fun c => (a c).sub _ (hx c)

theorem inhabit (p : Box) : ∃ x, p.mem x :=
  ⟨fun c => Classical.choose (p.atC c).nonempty,
    fun c => Classical.choose_spec (p.atC c).nonempty⟩

end Box

-- One-dimensional fusion.

namespace Fusion

variable {v : Nat → Front}

def Limit (v : Nat → Front) (x : Bits) : Prop := ∀ n, (v n).ok x

theorem later (push : ∀ n, (v n).Push (v (n+1))) {m n : Nat} (le : m ≤ n) :
    (v m).Push (v n) := by
  induction le with
  | refl => exact Front.Push.refl _
  | step _ ih => exact ih.trans (push _)

/-- Every protected prefix has an extension in the infinite intersection. -/
theorem through (push : ∀ n, (v n).Push (v (n+1)))
    (ub : ∀ i, ∃ n, i < (v n).h) (m : Nat) (a : Bits) (ha : (v m).ok a) :
    ∃ x, Limit v x ∧ Agree (v m).h a x := by
  let Y := fun i : Nat => {x // (v (m+i)).ok x}
  let step : (i : Nat) → Y i → Y (i+1) := fun i x =>
    ⟨Classical.choose ((push (m+i)).keep x.val x.property),
      (Classical.choose_spec ((push (m+i)).keep x.val x.property)).1⟩
  let y : (i : Nat) → Y i := Nat.rec (motive := Y) ⟨a,ha⟩ step
  have agreeStep (i : Nat) : Agree (v (m+i)).h (y i).val (y (i+1)).val :=
    (Classical.choose_spec ((push (m+i)).keep (y i).val (y i).property)).2
  have coherent (i j : Nat) (le : i ≤ j) :
      Agree (v (m+i)).h (y i).val (y j).val := by
    induction le with
    | refl => exact Agree.refl _ _
    | @step j le ih =>
      have e := (later push (Nat.add_le_add_left le m)).len
      exact ih.trans ((agreeStep j).down e)
  let ix := fun i => Classical.choose (ub i)
  have idx (i : Nat) : i < (v (m+ix i)).h :=
    Nat.lt_of_lt_of_le (Classical.choose_spec (ub i))
      (later push (show ix i ≤ m+ix i by omega)).len
  let x : Bits := fun i => (y (ix i)).val i
  have matchAll (j : Nat) : Agree (v (m+j)).h (y j).val x := by
    intro i hi
    have t := coherent j (max j (ix i)) (Nat.le_max_left _ _)
    have u := coherent (ix i) (max j (ix i)) (Nat.le_max_right _ _)
    exact (t i hi).trans (u i (idx i)).symm
  refine ⟨x,?_,matchAll 0⟩
  intro n
  obtain ⟨l,hl⟩ := ub (v n).depth
  let j := max n l
  have ok := (later push (show n ≤ m+j by unfold j; omega)).sub _ (y j).property
  have high := (later push (show l ≤ m+j by unfold j; omega)).len
  exact (v n).clopen _ _ ok ((matchAll j).down (by omega))

theorem perfect (push : ∀ n, (v n).Push (v (n+1)))
    (grow : ∀ m, ∃ n, m ≤ n ∧ (v n).Grows (v (n+1)) n) :
    Perfect (Limit v) := by
  have ub (i : Nat) : ∃ n, i < (v n).h := by
    obtain ⟨n,le,g⟩ := grow i
    exact ⟨n+1,Nat.lt_of_le_of_lt le g.1⟩
  constructor
  · obtain ⟨x,hx⟩ := (v 0).nonempty
    obtain ⟨y,hy,_⟩ := through push ub 0 x hx
    exact ⟨y,hy⟩
  · intro x hx
    have bad : ∃ n, ¬ (v n).ok x := by
      apply Classical.byContradiction
      intro no
      exact hx (fun n => Classical.byContradiction (fun h => no ⟨n,h⟩))
    obtain ⟨n,hn⟩ := bad
    exact ⟨(v n).depth,fun y a hy => hn ((v n).clopen y x (hy n) a.symm)⟩
  · intro x hx i
    obtain ⟨m,hm⟩ := ub i
    obtain ⟨n,le,g⟩ := grow m
    obtain ⟨y,hy,agree,apart⟩ := g.2 x (hx (n+1))
    obtain ⟨z,hz,c⟩ := through push ub (n+1) y hy
    have lo := (later push le).len
    have hi := (push n).len
    refine ⟨z,hz,(agree.trans (c.down hi)).down (by omega),?_⟩
    intro eq
    subst z
    exact apart c.symm

end Fusion

-- Finite covers of the space of input points.

theorem finite_patterns (l : List (Nat × Nat)) :
    ∃ r : List Point, ∀ x : Point, ∃ a ∈ r, ∀ e ∈ l, a e.1 e.2 = x e.1 e.2 := by
  induction l with
  | nil => exact ⟨[fun _ _ => false], fun _ => ⟨fun _ _ => false,by simp,by simp⟩⟩
  | cons e l ih =>
    obtain ⟨r,hr⟩ := ih
    let setbit := fun (a : Point) (b : Bool) (c i : Nat) =>
      if (c,i) = e then b else a c i
    refine ⟨r.flatMap (fun a => [setbit a false,setbit a true]),?_⟩
    intro x
    obtain ⟨a,ha,he⟩ := hr x
    refine ⟨setbit a (x e.1 e.2),List.mem_flatMap.mpr ⟨a,ha,?_⟩,?_⟩
    · cases (x e.1 e.2) <;> simp
    · intro d hd
      by_cases eq : d = e
      · subst d
        simp [setbit]
      · have hb : d ∈ l := (List.mem_cons.mp hd).resolve_left eq
        simpa [setbit,eq] using he d hb

theorem Box.cover (p : Box) :
    ∃ l : List Point, ∀ x : Point, ∃ a ∈ l, ∀ c,
      Agree (p.atC c).h (a c) (x c) := by
  let pairs := (List.range p.bound).flatMap (fun c =>
    (List.range (p.atC c).h).map fun i => (c,i))
  obtain ⟨r,hr⟩ := finite_patterns pairs
  refine ⟨r,?_⟩
  intro x
  obtain ⟨a,ha,h⟩ := hr x
  refine ⟨a,ha,?_⟩
  intro c i hi
  have hc : c < p.bound := by
    by_cases le : p.bound ≤ c
    · rw [p.away c le] at hi
      simp [Front.full] at hi
    · omega
  exact h (c,i) (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩)

/-- Uniform finite bound on the values of an arbitrary function over
the first n integers. -/
theorem prefix_bound (f : Nat → Nat) (n : Nat) :
    ∃ B, ∀ i, i < n → f i ≤ B := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨max b (f n),?_⟩
    intro i hi
    by_cases e : i = n
    · subst i; omega
    · have := hb i (by omega)
      omega

def Near (n : Nat) (x y : Point) : Prop := ∀ c, c < n → Agree n (x c) (y c)

/-- An open cylinder inside the box, also fixing the current cell. -/
theorem Box.neighborhood (p : Box) (x : Point) (hx : p.mem x) :
    ∃ N, ∀ y, Near N x y →
      p.mem y ∧ ∀ c, Agree (p.atC c).h (x c) (y c) := by
  obtain ⟨b,h⟩ := prefix_bound (fun c => max (p.atC c).depth (p.atC c).h) p.bound
  refine ⟨max b p.bound,?_⟩
  intro y hy
  have each (c : Nat) : (p.atC c).ok (y c) ∧ Agree (p.atC c).h (x c) (y c) := by
    by_cases le : p.bound ≤ c
    · rw [p.away c le]
      exact ⟨trivial,by simp [Agree,Front.full]⟩
    · have z := h c (by omega)
      have e := hy c (by omega)
      exact ⟨(p.atC c).clopen _ _ (hx c) (e.down (by omega)),e.down (by omega)⟩
  exact ⟨fun c => (each c).1,fun c => (each c).2⟩

end Sacks

/-!
# Matched coordinates of a pair of blocks

'owner c = none' means c is on the common root. Other coordinates
belong to a pair of blocks. For each pair and each possible matching
index, 'mate' exchanges the two corresponding sets of coordinates
via a bijection, leaving everything else fixed. These exchanges need
not be computable.
-/


namespace Sacks

structure Layout where
  owner : Nat → Option Slot
  mate : Slot → Nat → Nat → Nat
  flip (s : Slot) (i c : Nat) : mate s i (mate s i c) = c
  owns (s : Slot) (i c : Nat) : mate s i c ≠ c → owner c = some s
  disjoint (s : Slot) (c i j : Nat) :
    mate s i c ≠ c → mate s j c ≠ c → i = j

namespace Layout

variable (L : Layout)

/-- The private matching sets for distinct indices are disjoint, so
even after any finite changes a matching set is still untouched. -/
theorem fresh (s : Slot) (n : Nat) : ∃ i, ∀ c, c < n → L.mate s i c = c := by
  have aux (m : Nat) : ∀ r, ∃ i, r ≤ i ∧ ∀ c, c < m → L.mate s i c = c := by
    induction m with
    | zero => exact fun r => ⟨r,Nat.le_refl _,by omega⟩
    | succ m ih =>
      intro r
      by_cases moved : ∃ j, L.mate s j m ≠ m
      · obtain ⟨j,hj⟩ := moved
        obtain ⟨i,hi,ok⟩ := ih (max r (j+1))
        refine ⟨i,by omega,?_⟩
        intro c hc
        by_cases eq : c = m
        · subst c
          apply Classical.byContradiction
          intro h
          have bad := L.disjoint s m i j h hj
          omega
        · exact ok c (by omega)
      · obtain ⟨i,hi,ok⟩ := ih r
        refine ⟨i,hi,?_⟩
        intro c hc
        by_cases eq : c = m
        · subst c
          exact Classical.byContradiction (fun h => moved ⟨i,h⟩)
        · exact ok c (by omega)
  obtain ⟨i,_,h⟩ := aux n 0
  exact ⟨i,h⟩

def active (s : Slot) (c : Nat) : Prop := L.owner c = none ∨ L.owner c = some s

def Same (s : Slot) (p q : Box) : Prop :=
  ∀ c, L.owner c = some s → p.atC c = q.atC c

def Cell (p : Box) (s : Slot) (x y : Point) : Prop :=
  ∀ c, L.active s c → Agree (p.atC c).h (x c) (y c)

def localNear (s : Slot) (n : Nat) (x y : Point) : Prop :=
  ∀ c, L.active s c → c < n → Agree n (x c) (y c)

def Diag (s : Slot) (i : Nat) (x : Point) : Prop :=
  ∀ c, x c = x (L.mate s i c)

def diagonal (s : Slot) (i : Nat) (x : Point) : Point :=
  fun c => x (min c (L.mate s i c))

theorem on_diag (s : Slot) (i : Nat) (x : Point) :
    L.Diag s i (L.diagonal s i x) := by
  intro c
  simp [diagonal,L.flip,Nat.min_comm]

/-- Restrictions and protection agree between matched leaves and none
of the matched coordinates has split. -/
def Balance (s : Slot) (i : Nat) (p : Box) : Prop :=
  ∀ c, L.mate s i c ≠ c →
    (p.atC c).h = 0 ∧ p.atC c = p.atC (L.mate s i c)

theorem balance_same {p q : Box} {s : Slot} {i : Nat} (h : L.Same s p q)
    (a : L.Balance s i p) : L.Balance s i q := by
  intro c hc
  have hd : L.mate s i (L.mate s i c) ≠ L.mate s i c := by
    rw [L.flip]
    exact Ne.symm hc
  rw [← h c (L.owns _ _ _ hc),← h _ (L.owns _ _ _ hd)]
  exact a c hc

theorem new_match (p : Box) (s : Slot) : ∃ i, L.Balance s i p := by
  obtain ⟨i,h⟩ := L.fresh s p.bound
  refine ⟨i,?_⟩
  intro c hc
  have le : p.bound ≤ c := Nat.le_of_not_gt (fun h' => hc (h _ h'))
  have le' : p.bound ≤ L.mate s i c := by
    apply Nat.le_of_not_gt
    intro lt
    have eq := h _ lt
    rw [L.flip] at eq
    exact hc eq.symm
  simp [p.away c le, p.away _ le',Front.full]

theorem diag_in {p : Box} {s : Slot} {i : Nat} {x : Point}
    (b : L.Balance s i p) (hx : p.mem x) : p.mem (L.diagonal s i x) := by
  intro c
  unfold diagonal
  by_cases eq : c ≤ L.mate s i c
  · rw [Nat.min_eq_left eq]
    exact hx _
  · have he := (b c (by omega)).2
    rw [Nat.min_eq_right (by omega),he]
    exact hx _

/-- Prolongations that preserve the protected levels and only change
the root and one pair. -/
structure Local (s : Slot) (p q : Box) : Prop where
  push : p.Push q
  heights : ∀ c, (p.atC c).h = (q.atC c).h
  other : ∀ t, t ≠ s → L.Same t p q

theorem Local.refl (s : Slot) (p : Box) : L.Local s p p :=
  ⟨Box.Push.refl _,fun _ => rfl,fun _ _ _ _ => rfl⟩

theorem Local.trans {p q r : Box} {s : Slot}
    (h : L.Local s p q) (g : L.Local s q r) : L.Local s p r :=
  ⟨h.push.trans g.push,fun c => (h.heights c).trans (g.heights c),
    fun t ht c hc => (h.other t ht c hc).trans (g.other t ht c hc)⟩

/-- To fix a neighborhood of a point, take the finite set of input
coordinates needed and include their mates. -/
def useC (s : Slot) (i n c : Nat) : Prop :=
  L.active s c ∧ (c < n ∨ L.mate s i c < n)

theorem paired_use (s : Slot) (i n c : Nat) :
    L.useC s i n c ↔ L.useC s i n (L.mate s i c) := by
  by_cases eq : L.mate s i c = c
  · rw [eq]
  have he : L.mate s i (L.mate s i c) ≠ L.mate s i c := by
    rw [L.flip]
    exact Ne.symm eq
  have a : L.active s c := Or.inr (L.owns _ _ _ eq)
  have a' : L.active s (L.mate s i c) := Or.inr (L.owns _ _ _ he)
  simp [useC,a,a',L.flip,or_comm]

theorem use_bounded (s : Slot) (i n : Nat) :
    ∃ B, ∀ c, L.useC s i n c → c < B := by
  obtain ⟨b,h⟩ := prefix_bound (L.mate s i) n
  refine ⟨max n (b+1),?_⟩
  intro c hc
  rcases hc.2 with h1 | h2
  · omega
  · have le := h _ h2
    rw [L.flip] at le
    omega

open Classical in
noncomputable def narrow (s : Slot) (i n : Nat) (p : Box) (x : Point) (hx : p.mem x) :
    Box where
  atC := fun c => if L.useC s i n c then (p.atC c).lock (x c) (hx c) n else p.atC c
  bound := max p.bound (Classical.choose (L.use_bounded s i n))
  away := by
    intro c le
    have h := Classical.choose_spec (L.use_bounded s i n) c
    have h' : ¬ L.useC s i n c := fun a => by have := h a; omega
    rw [if_neg h',p.away c (by omega)]

theorem narrow_local (s : Slot) (i n : Nat) (p : Box) (x : Point) (hx : p.mem x) :
    L.Local s p (L.narrow s i n p x hx) := by
  constructor
  · intro c
    simp only [narrow]
    split
    · exact Front.lock_push _ _ _ _
    · exact Front.Push.refl _
  · intro c
    simp only [narrow]
    split <;> rfl
  · intro t ht c hc
    have hu : ¬ L.useC s i n c := by
      intro h
      have a := h.1
      simp [active,hc,ht] at a
    simp [narrow,hu]

theorem narrow_near {s : Slot} {i n : Nat} {p : Box} {x y : Point} {hx : p.mem x}
    (hy : (L.narrow s i n p x hx).mem y) (cell : L.Cell p s x y) :
    L.localNear s n x y := by
  intro c active lt
  have z := hy c
  have he : L.useC s i n c := ⟨active,Or.inl lt⟩
  simp only [narrow,if_pos he] at z
  exact z.2 (cell c active)

-- Symmetric restrictions along the matching diagonal.

theorem narrow_bal {s : Slot} {i : Nat} {p : Box} {x : Point}
    (hx : p.mem x) (b : L.Balance s i p) (d : L.Diag s i x) (n : Nat) :
    L.Balance s i (L.narrow s i n p x hx) := by
  intro c hc
  have e := b c hc
  have le := (L.narrow_local s i n p x hx).heights c
  refine ⟨le.symm.trans e.1,?_⟩
  have compat : ∀ {a b : Front} {u v : Bits} {hu : a.ok u} {hv : b.ok v},
        a = b → u = v → a.lock u hu n = b.lock v hv n := by
    intro a b u v hu hv ea eu
    subst b
    subst v
    rfl
  by_cases h : L.useC s i n c
  · simp only [narrow,if_pos h,if_pos ((L.paired_use s i n c).mp h)]
    exact compat e.2 (d c)
  · have h' := mt (L.paired_use s i n c).mpr h
    simp only [narrow,if_neg h,if_neg h']
    exact e.2

/-- The two matching parts have the same finite data even when they
are free to vary independently beyond that data. -/
theorem near_diag {s : Slot} {i n : Nat} {p : Box} {x y : Point} {hx : p.mem x}
    (b : L.Balance s i p) (d : L.Diag s i x)
    (hy : (L.narrow s i n p x hx).mem y) :
    L.localNear s n y (L.diagonal s i y) := by
  have lock (c : Nat) (hc : L.mate s i c ≠ c) (u : L.useC s i n c) :
      Agree n (x c) (y c) := by
    have a := hy c
    simp only [narrow,if_pos u] at a
    exact a.2 (by rw [(b c hc).1]; simp [Agree])
  intro c active lt
  unfold diagonal
  by_cases le : c ≤ L.mate s i c
  · rw [Nat.min_eq_left le]
    exact Agree.refl _ _
  · rw [Nat.min_eq_right (by omega)]
    have ne : L.mate s i c ≠ c := by omega
    have ne' : L.mate s i (L.mate s i c) ≠ L.mate s i c := by rw [L.flip]; omega
    have u : L.useC s i n c := ⟨active,Or.inl lt⟩
    have a := lock c ne u
    have a' := lock _ ne' ((L.paired_use s i n c).mp u)
    rw [← d c] at a'
    exact a.symm.trans a'

/-- Process finitely many requests in succession. Earlier bounds can
be enlarged, and conclusions on a whole box are inherited by subboxes. -/
theorem many {D : Type} {s : Slot} {p : Box} (inv : Box → Prop)
    (target : D → Point → Nat → Prop) (items : List D)
    (h0 : inv p)
    (mono : ∀ d x m n, m ≤ n → target d x m → target d x n)
    (one : ∀ d ∈ items, ∀ q, L.Local s p q → inv q →
      ∃ r m, L.Local s q r ∧ inv r ∧ ∀ x, r.mem x → target d x m) :
    ∃ q M, L.Local s p q ∧ inv q ∧ ∀ d ∈ items, ∀ x, q.mem x → target d x M := by
  induction items with
  | nil => exact ⟨p,0,Local.refl L s p,h0,by simp⟩
  | cons d ds ih =>
    obtain ⟨q,m,a,hq,w⟩ := ih (fun e he => one e (List.mem_cons_of_mem _ he))
    obtain ⟨r,n,b,hr,t⟩ := one d (List.mem_cons_self ..) q a hq
    refine ⟨r,max n m,Local.trans L a b,hr,?_⟩
    intro e he x hx
    rcases List.mem_cons.mp he with eq|hin
    · subst e
      exact mono d x n _ (by omega) (t x hx)
    · exact mono e x m _ (by omega) (w e hin x (b.push.sub _ hx))

theorem in_cell {p q : Box} {s : Slot} {x y z : Point}
    (pq : L.Local s p q) (hx : L.Cell p s z x) (hy : L.Cell p s z y) :
    L.Cell q s x y := by
  intro c hc
  rw [← pq.heights]
  exact (hx c hc).symm.trans (hy c hc)

end Layout
end Sacks

/-!
# A gap followed by a detectable first disagreement

The hypotheses below are extensional. 'obs x s (e,f) t' is true just
when t is the first observed disagreement of the two programs of
indices e and f on the two oracles in slot s. The index 'idx' is
available to the proof only. The decoder tests all index pairs below
a cutoff. The topology is expressed with explicit prefix bounds.
-/


namespace Sacks

abbrev Programs := Nat × Nat
def Under (e : Programs) (K : Nat) : Prop := e.1 ≤ K ∧ e.2 ≤ K

def programs (K : Nat) : List Programs :=
  (List.range (K+1)).flatMap fun e => (List.range (K+1)).map fun f => (e,f)

theorem in_list {e : Programs} {K : Nat} : e ∈ programs K ↔ Under e K := by
  obtain ⟨a,b⟩ := e
  simp [programs,List.mem_flatMap,Under,Nat.lt_succ_iff]

/-- A finite, executable search at a single time. -/
def checkTime (seen : Slot → Programs → Nat → Bool) : Trace :=
  fun s k t => (programs k).any (fun e => seen s e t)

theorem time_iff {seen : Slot → Programs → Nat → Bool} {s : Slot} {k t : Nat} :
    checkTime seen s k t = true ↔ ∃ e, Under e k ∧ seen s e t = true := by
  simp [checkTime,List.any_eq_true,in_list]

structure Observations (L : Layout) where
  obs : Point → Slot → Programs → Nat → Bool
  idx : Point → Slot → Nat → Programs
  unique (x s e m n) : obs x s e m = true → obs x s e n = true → m = n
  small (s i) : ∃ k, ∀ x, Under (idx x s i) k
  finite (s i K H) : ∃ N, ∀ x y, L.localNear s N x y →
    idx x s i = idx y s i ∧
    ∀ e, Under e K → ∀ t, t ≤ H → obs x s e t = obs y s e t
  correct (s i x) : L.Diag s i x → ∀ t, obs x s (idx x s i) t = false
  dense (s i x N) : ∃ y t, Near N x y ∧ obs y s (idx y s i) t = true

namespace Observations
variable {L : Layout} (O : Observations L)

def mark (x : Point) : Trace := checkTime (O.obs x)

def Chosen (p : Box) (s : Slot) (k : Nat) : Prop :=
  ∃ i, L.Balance s i p ∧ ∀ x, Under (O.idx x s i) k

def Bounded (p : Box) (s : Slot) (i K M : Nat) : Prop :=
  ∀ x, p.mem x → L.Diag s i x → ∀ e, Under e K →
    ∀ t, O.obs x s e t = true → t ≤ M

def Prepared (p : Box) (s : Slot) (k K M : Nat) : Prop :=
  ∃ i, L.Balance s i p ∧ (∀ x, Under (O.idx x s i) k) ∧ O.Bounded p s i K M

theorem reserve (p : Box) (s : Slot) : ∃ k, O.Chosen p s k := by
  obtain ⟨i,h⟩ := L.new_match p s
  obtain ⟨k,hk⟩ := O.small s i
  exact ⟨k,i,h,hk⟩

theorem keep_chosen {p q : Box} {s : Slot} {k : Nat}
    (same : L.Same s p q) (h : O.Chosen p s k) : O.Chosen q s k := by
  obtain ⟨i,b,hk⟩ := h
  exact ⟨i,L.balance_same same b,hk⟩

theorem keep_prepared {p q : Box} {s : Slot} {k K M : Nat}
    (pq : p.Push q) (same : L.Same s p q)
    (h : O.Prepared p s k K M) : O.Prepared q s k K M := by
  obtain ⟨i,b,hk,g⟩ := h
  exact ⟨i,L.balance_same same b,hk,fun x hx => g x (pq.sub x hx)⟩

/-- The finite upper bound on the diagonal is chosen before the
desired length of the gap is given. -/
theorem prepare {p : Box} {s : Slot} {k : Nat}
    (h : O.Chosen p s k) (K : Nat) :
    ∃ q M, L.Local s p q ∧ O.Prepared q s k K M := by
  obtain ⟨i,b,small⟩ := h
  obtain ⟨seeds,cover⟩ := p.cover
  let items := seeds.flatMap (fun a => (programs K).map (fun e => (a,e)))
  let goal := fun (d : Point × Programs) (x : Point) (m : Nat) =>
    L.Cell p s d.1 x → L.Diag s i x → ∀ t, O.obs x s d.2 t = true → t ≤ m
  have mono : ∀ d x m n, m ≤ n → goal d x m → goal d x n := by
    intro d x m n hmn g c hd t ht
    exact Nat.le_trans (g c hd t ht) hmn
  have one : ∀ d ∈ items, ∀ q, L.Local s p q → L.Balance s i q →
      ∃ r m, L.Local s q r ∧ L.Balance s i r ∧ ∀ x, r.mem x → goal d x m := by
    intro d hd q pq bal
    by_cases yes : ∃ x t, q.mem x ∧ L.Cell p s d.1 x ∧ L.Diag s i x ∧
        O.obs x s d.2 t = true
    · obtain ⟨x,t,hx,cell,diag,occ⟩ := yes
      obtain ⟨N,fin⟩ := O.finite s i (max d.2.1 d.2.2) t
      refine ⟨L.narrow s i N q x hx,t,L.narrow_local ..,L.narrow_bal hx bal diag N,?_⟩
      intro y hy cy _ t' obs
      have loc := L.narrow_near hy (L.in_cell pq cell cy)
      have cap : Under d.2 (max d.2.1 d.2.2) := ⟨Nat.le_max_left ..,Nat.le_max_right ..⟩
      have eq := (fin x y loc).2 d.2 cap t (Nat.le_refl _)
      have time := O.unique y s d.2 t' t obs (eq.symm.trans occ)
      exact Nat.le_of_eq time
    · refine ⟨q,0,Layout.Local.refl L s q,bal,?_⟩
      intro x hx cell diag t ht
      exact False.elim (yes ⟨x,t,hx,cell,diag,ht⟩)
  obtain ⟨q,M,pq,bal,all⟩ := L.many (L.Balance s i) goal items b mono one
  refine ⟨q,M,pq,i,bal,small,?_⟩
  intro x hx diag e he t ht
  obtain ⟨a,ha,hax⟩ := cover x
  have In : (a,e) ∈ items :=
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨e,in_list.mpr he,rfl⟩⟩
  exact all (a,e) In x hx (fun c _ => hax c) diag t ht

-- The dense disagreement is used only in genuine product boxes.

theorem force_hits (p : Box) (s : Slot) (i : Nat) :
    ∃ q M, L.Local s p q ∧ ∀ x, q.mem x →
      ∃ t, t ≤ M ∧ O.obs x s (O.idx x s i) t = true := by
  obtain ⟨seeds,cover⟩ := p.cover
  let goal := fun (a x : Point) (m : Nat) =>
    L.Cell p s a x → ∃ t, t ≤ m ∧ O.obs x s (O.idx x s i) t = true
  have mono : ∀ a x m n, m ≤ n → goal a x m → goal a x n := by
    intro a x m n le g c
    obtain ⟨t,ht,ho⟩ := g c
    exact ⟨t,Nat.le_trans ht le,ho⟩
  have one : ∀ a ∈ seeds, ∀ q, L.Local s p q → True →
      ∃ r t, L.Local s q r ∧ True ∧ ∀ x, r.mem x → goal a x t := by
    intro a _ q pq _
    by_cases meet : ∃ x, q.mem x ∧ L.Cell p s a x
    · obtain ⟨x,hx,cell⟩ := meet
      obtain ⟨n,close⟩ := q.neighborhood x hx
      obtain ⟨y,t,near,ev⟩ := O.dense s i x n
      have hy := (close y near).1
      have cy : L.Cell p s a y := by
        intro c act
        have h := (close y near).2 c
        rw [← pq.heights] at h
        exact (cell c act).trans h
      obtain ⟨k,small⟩ := O.small s i
      obtain ⟨N,fin⟩ := O.finite s i k t
      refine ⟨L.narrow s i N q y hy,t,L.narrow_local ..,trivial,?_⟩
      intro z hz cz
      have loc := L.narrow_near hz (L.in_cell pq cy cz)
      obtain ⟨idx,agree⟩ := fin y z loc
      refine ⟨t,Nat.le_refl _,?_⟩
      rw [← idx,← agree _ (small y) t (Nat.le_refl _)]
      exact ev
    · refine ⟨q,0,Layout.Local.refl L s q,trivial,?_⟩
      intro x hx cell
      exact False.elim (meet ⟨x,hx,cell⟩)
  obtain ⟨q,M,pq,_,all⟩ := L.many (fun _ => True) goal seeds trivial mono one
  refine ⟨q,M,pq,?_⟩
  intro x hx
  obtain ⟨a,ha,h⟩ := cover x
  exact all a ha x hx (fun c _ => h c)

theorem finish {p : Box} {s : Slot} {k K M : Nat}
    (h : O.Prepared p s k K M) (H : Nat) (_hM : M ≤ H) :
    ∃ q N, H < N ∧ L.Local s p q ∧ ∀ x, q.mem x → Gap (O.mark x) s k K M H N := by
  obtain ⟨i,b,small,bounded⟩ := h
  obtain ⟨N,fin⟩ := O.finite s i (max k K) H
  obtain ⟨a,ha⟩ := p.inhabit
  let z := L.diagonal s i a
  have dz : L.Diag s i z := L.on_diag s i a
  have hz : p.mem z := L.diag_in b ha
  let q := L.narrow s i N p z hz
  have pq : L.Local s p q := L.narrow_local ..
  obtain ⟨r,U,qr,hits⟩ := O.force_hits q s i
  refine ⟨r,max U (H+1),by omega,Layout.Local.trans L pq qr,?_⟩
  intro x hx c lo hi
  have xq := qr.push.sub x hx
  let y := L.diagonal s i x
  have dy : L.Diag s i y := L.on_diag s i x
  have hy : p.mem y := L.diag_in b (pq.push.sub x xq)
  have near : L.localNear s N x y := L.near_diag b dz xq
  obtain ⟨idx,same⟩ := fin x y near
  constructor
  · intro t gt le
    cases hmark : O.mark x s c t
    · rfl
    · obtain ⟨e,he,ev⟩ := time_iff.mp hmark
      obtain ⟨l,u⟩ := he
      have eq := same e ⟨by omega,by omega⟩ t le
      have early := bounded y hy dy e ⟨by omega,by omega⟩ t (eq.symm.trans ev)
      omega
  · obtain ⟨t,ht,ev⟩ := hits x hx
    obtain ⟨u,v⟩ := small x
    have late : H < t := by
      apply Nat.lt_of_not_ge
      intro le
      have eq := same _ (show Under (O.idx x s i) (max k K) from ⟨by omega,by omega⟩) t le
      rw [eq,idx,O.correct s i y dy] at ev
      contradiction
    exact ⟨t,late,by omega,time_iff.mpr ⟨O.idx x s i,⟨by omega,by omega⟩,ev⟩⟩

end Observations
end Sacks

/-!
# The product coding lemma

This file assembles the finite construction and proves a theorem on
actual products of nonempty perfect sets. The functions of a point
needed here are the individual tests and selection indices described
by Observations. No forcing or models of set theory are imported.
-/

namespace Sacks

namespace Layout
variable (L : Layout)

def scheduled (n c : Nat) : Prop :=
  c ≤ n ∧ ∀ s, L.owner c = some s → s.1.val = n % 3

theorem often (c m : Nat) : ∃ n, m ≤ n ∧ L.scheduled n c := by
  cases e : L.owner c with
  | none =>
    refine ⟨max c m,Nat.le_max_right ..,Nat.le_max_left ..,?_⟩
    intro s h
    simp [e] at h
  | some a =>
    let n := 3 * (c + m) + a.1.val
    refine ⟨n,by unfold n; omega,by unfold n; omega,?_⟩
    intro s h
    have eq := Option.some.inj (h.symm.trans e)
    subst s
    unfold n
    omega

def Grow (n : Nat) (p q : Box) : Prop :=
  ∀ c, L.scheduled n c → (p.atC c).Grows (q.atC c) n

open Classical in
noncomputable def next (p : Box) (n : Nat) : Box where
  atC := fun c => if L.scheduled n c then (p.atC c).divide n else p.atC c
  bound := max p.bound (n+1)
  away := by
    intro c hc
    have no : ¬ L.scheduled n c := fun h => by have := h.1; omega
    rw [if_neg no, p.away c (by omega)]

theorem next_push (p : Box) (n : Nat) : p.Push (L.next p n) := by
  intro c
  simp only [next]
  split
  · exact Front.divide_push _ _
  · exact Front.Push.refl _

theorem next_same (p : Box) (n m : Nat) (hm : m%3 ≠ n%3) (b : Bool) :
    L.Same (slot m b) p (L.next p n) := by
  intro c hc
  have no : ¬ L.scheduled n c := fun h => hm (h.2 (slot m b) hc)
  simp [next,no]

theorem next_grow (p : Box) (n : Nat) : L.Grow n p (L.next p n) := by
  intro c hc
  simp only [next,if_pos hc]
  exact Front.divide_grows _ _

end Layout

namespace Observations
variable {L : Layout} (O : Observations L)

def productFrame : Frame Box Point where
  mem := Box.mem
  trace := O.mark
  push := Box.Push
  same := L.Same
  grow := L.Grow
  reserve := O.Chosen
  ready := O.Prepared

def productArena : Arena Box Point where
  toFrame := O.productFrame
  trans := Box.Push.trans
  subset := Box.Push.sub
  same_trans := fun a b c h => (a c h).trans (b c h)
  grow_left := fun a b c h => Front.Grows.left (a c) (b c h)
  keep_res := fun _ same => O.keep_chosen same
  keep_ready := O.keep_prepared
  select := O.reserve
  prepare := by
    intro p s k reserve K _
    obtain ⟨q,M,a,h⟩ := O.prepare reserve K
    exact ⟨q,M,⟨a.push,a.other⟩,h⟩
  finish := by
    intro p s k K M ready H le
    obtain ⟨q,N,lt,a,g⟩ := O.finish ready H le
    exact ⟨q,N,lt,⟨a.push,a.other⟩,g⟩
  split := fun p n => ⟨L.next p n,⟨L.next_push p n,L.next_same p n⟩,L.next_grow p n⟩

/-- Uniform coding on a product of perfect sets. The search for a
successful fuel bound can be done by trying 0,1,2,...; no unsuccessful
choice can report a false bit. The oracle inputs are the event tests,
which are bounded computations on the twelve real oracles in the paper. -/
theorem perfectProduct (d : Bits) :
    ∃ (S : Nat → Bits → Prop) (i j : Nat) (bound : Nat → Nat), i < j ∧
      (∀ c, Perfect (S c)) ∧
      ∀ x : Point, (∀ c, S c (x c)) → ∀ n,
        readBit (O.mark x) i j n (bound n) = some (d n) ∧
        (∀ g b, readBit (O.mark x) i j n g = some b → b = d n) := by
  obtain ⟨v,i,j,bound,lt,pr,ok⟩ := O.productArena.encode Box.full d
  let S := fun c => Fusion.Limit (fun n => (v n).atC c)
  refine ⟨S,i,j,bound,lt,?_,?_⟩
  · intro c
    apply Fusion.perfect
    · exact fun n => (pr n).1 c
    · intro m
      obtain ⟨n,le,sch⟩ := L.often c m
      exact ⟨n,le,(pr n).2 c sch⟩
  · intro x hx
    exact (ok x (fun n c => hx c n)).2

end Observations
end Sacks

/-!
# First disagreements of oracle programs

The data of a machine are its bounded simulations and the finite
oracle-use property at bounded indices, arguments and times. For
ordinary Turing machines this property follows from the finite binary
tree of answers to boundedly many oracle queries. The procedure
'decode' below is an executable finite search, relative to 'run'.
It is given the twelve oracles, never their selection indices.

No specific enumeration of Turing machines or forcing names is built
into this file. Its result is parametric in the bounded simulations and
in the readings described on the product.
-/


namespace Sacks
abbrev Twelve := Slot → Bool → Bits

structure Machine where
  run : Bits → Nat → Nat → Nat → Option Nat
  uses : ∀ K H : Nat, ∃ n, ∀ x y : Bits, Agree n x y →
    ∀ e m t : Nat, e ≤ K → m ≤ H → t ≤ H → run x e m t = run y e m t

namespace Machine
variable (U : Machine)

/-- An unfinished computation at the given stage is represented by 'none'. -/
def clash (a b : Option Nat) : Bool :=
  match a,b with
  | some i,some j => decide (i ≠ j)
  | _,_ => false

theorem clash_iff {a b : Option Nat} :
    clash a b = true ↔ ∃ i j, a = some i ∧ b = some j ∧ i ≠ j := by
  cases a <;> cases b <;> simp [clash]

def seen (o : Twelve) (s : Slot) (e : Programs) (t : Nat) : Bool :=
  (List.range (t+1)).any fun m =>
    clash (U.run (o s false) e.1 m t) (U.run (o s true) e.2 m t)

theorem seen_iff {o : Twelve} {s : Slot} {e : Programs} {t : Nat} :
    U.seen o s e t = true ↔ ∃ m, m ≤ t ∧ ∃ a b,
      U.run (o s false) e.1 m t = some a ∧
      U.run (o s true) e.2 m t = some b ∧ a ≠ b := by
  simp [seen,List.any_eq_true,clash_iff,Nat.lt_succ_iff]

def first (o : Twelve) (s : Slot) (e : Programs) (t : Nat) : Bool :=
  U.seen o s e t && !((List.range t).any (U.seen o s e))

theorem first_iff {o : Twelve} {s : Slot} {e : Programs} {t : Nat} :
    U.first o s e t = true ↔ U.seen o s e t = true ∧
      ¬ ∃ u, u < t ∧ U.seen o s e u = true := by
  rw [first,Bool.and_eq_true]
  have eq : ∀ b : Bool, (!b) = true ↔ ¬ b = true := by intro b; cases b <;> decide
  rw [eq,List.any_eq_true]
  simp only [List.mem_range]

theorem unique {o : Twelve} {s : Slot} {e : Programs} {t u : Nat}
    (a : U.first o s e t = true) (b : U.first o s e u = true) : t = u := by
  obtain ⟨h,n⟩ := U.first_iff.mp a
  obtain ⟨g,m⟩ := U.first_iff.mp b
  have h1 : ¬ t < u := fun lt => m ⟨_,lt,h⟩
  have h2 : ¬ u < t := fun lt => n ⟨_,lt,g⟩
  omega

theorem can_find {o : Twelve} {s : Slot} {e : Programs} {t : Nat}
    (a : U.seen o s e t = true) : ∃ u, U.first o s e u = true := by
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases ex : ∃ u, u < n ∧ U.seen o s e u = true
    · obtain ⟨u,l,h⟩ := ex
      exact ih u l h
    · exact ⟨n,U.first_iff.mpr ⟨a,ex⟩⟩

theorem compare_seen {o o' : Twelve} {s : Slot} {K H : Nat}
    (same : ∀ b e m t, e ≤ K → m ≤ H → t ≤ H →
      U.run (o s b) e m t = U.run (o' s b) e m t)
    {f : Programs} (cap : Under f K) {t : Nat} (le : t ≤ H) :
    U.first o s f t = U.first o' s f t := by
  have seenEq (u : Nat) (hu : u ≤ t) : U.seen o s f u = true ↔ U.seen o' s f u = true := by
    rw [U.seen_iff,U.seen_iff]
    have help (m : Nat) (hm : m ≤ u) :=
      same false f.1 m u cap.1 (by omega) (by omega)
    have help' (m : Nat) (hm : m ≤ u) :=
      same true f.2 m u cap.2 (by omega) (by omega)
    constructor
    · rintro ⟨m,hm,a,b,x,y,n⟩
      exact ⟨m,hm,a,b,(help m hm).symm.trans x,(help' m hm).symm.trans y,n⟩
    · rintro ⟨m,hm,a,b,x,y,n⟩
      exact ⟨m,hm,a,b,(help m hm).trans x,(help' m hm).trans y,n⟩
  have old : (∃ u, u < t ∧ U.seen o s f u = true) ↔
             (∃ u, u < t ∧ U.seen o' s f u = true) := by
    constructor
    · rintro ⟨u,l,h⟩
      exact ⟨u,l,(seenEq u (Nat.le_of_lt l)).mp h⟩
    · rintro ⟨u,l,h⟩
      exact ⟨u,l,(seenEq u (Nat.le_of_lt l)).mpr h⟩
  have eq : U.first o s f t = true ↔ U.first o' s f t = true := by
    rw [U.first_iff,U.first_iff,seenEq t (Nat.le_refl _),old]
  cases h : U.first o s f t <;> cases k : U.first o' s f t <;> simp_all

def decode (o : Twelve) (i j n fuel : Nat) : Option Bool :=
  readBit (checkTime (U.first o)) i j n fuel

end Machine

-- Continuity and the two consequences of the forced reductions.

structure Readings (L : Layout) (U : Machine) where
  oracle : Point → Twelve
  index : Point → Slot → Nat → Bool → Nat
  bottom : Point → Slot → Nat → Bool → Nat → Nat
  oracle_finite (s w) : ∃ n, ∀ x y, L.localNear s n x y →
    ∀ b, Agree w (oracle x s b) (oracle y s b)
  index_finite (s i) : ∃ n, ∀ x y, L.localNear s n x y →
    index x s i = index y s i
  common (s i x) : L.Diag s i x → bottom x s i false = bottom x s i true
  sound (x s i b m t v) :
    U.run (oracle x s b) (index x s i b) m t = some v → bottom x s i b m = v
  separated (s i x n) : ∃ y m t a b, Near n x y ∧ m ≤ t ∧
    U.run (oracle y s false) (index y s i false) m t = some a ∧
    U.run (oracle y s true) (index y s i true) m t = some b ∧ a ≠ b

theorem finite_values {D : Type} (L : List D) (f : D → Nat) :
    ∃ B, ∀ d ∈ L, f d ≤ B := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max (f a) b,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with eq|hl
    · subst d; omega
    · have := h d hl
      omega

namespace Readings
variable {L : Layout} {U : Machine} (R : Readings L U)

def idx (x : Point) (s : Slot) (i : Nat) : Programs :=
  (R.index x s i false,R.index x s i true)

theorem small (s : Slot) (i : Nat) : ∃ k, ∀ x, Under (R.idx x s i) k := by
  obtain ⟨n,h⟩ := R.index_finite s i
  let pairs := (List.range n).flatMap (fun c => (List.range n).map (fun j => (c,j)))
  obtain ⟨r,hr⟩ := finite_patterns pairs
  obtain ⟨B,b⟩ := finite_values r (fun x => max (R.index x s i false) (R.index x s i true))
  refine ⟨B,?_⟩
  intro x
  obtain ⟨a,ha,hax⟩ := hr x
  have loc : L.localNear s n a x := by
    intro c _ hc j hj
    exact hax (c,j) (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩)
  have lower := b a ha
  unfold idx Under
  rw [← h a x loc]
  simp only
  omega

theorem no_event (s : Slot) (i : Nat) (x : Point) (diag : L.Diag s i x) (t : Nat) :
    U.first (R.oracle x) s (R.idx x s i) t = false := by
  cases eq : U.first (R.oracle x) s (R.idx x s i) t
  · rfl
  obtain ⟨m,_,a,b,h,g,ne⟩ := U.seen_iff.mp (U.first_iff.mp eq).1
  have hb := R.sound x s i false m t a h
  have ht := R.sound x s i true m t b g
  rw [R.common s i x diag] at hb
  exact False.elim (ne (hb.symm.trans ht))

def observations : Observations L where
  obs := fun x => U.first (R.oracle x)
  idx := R.idx
  unique := fun _ _ _ _ _ => U.unique
  small := R.small
  finite := by
    intro s i K H
    obtain ⟨w,uses⟩ := U.uses K H
    obtain ⟨n,hn⟩ := R.oracle_finite s w
    obtain ⟨m,hm⟩ := R.index_finite s i
    refine ⟨max n m,?_⟩
    intro x y loc
    have local1 : L.localNear s n x y := by
      intro c h lt
      exact (loc c h (by omega)).down (by omega)
    have local2 : L.localNear s m x y := by
      intro c h lt
      exact (loc c h (by omega)).down (by omega)
    constructor
    · simp [idx,hm x y local2]
    · intro f cap t le
      exact U.compare_seen (fun b => uses _ _ (hn x y local1 b)) cap le
  correct := R.no_event
  dense := by
    intro s i x n
    obtain ⟨y,m,t,a,b,h,l,c,d,ne⟩ := R.separated s i x n
    have hit : U.seen (R.oracle y) s (R.idx y s i) t = true :=
      U.seen_iff.mpr ⟨m,l,a,b,c,d,ne⟩
    obtain ⟨u,g⟩ := U.can_find hit
    exact ⟨y,u,h,g⟩

/-- For every target, a product of perfect sets and two natural
constants suffice. 'bound n' is uniform over the entire product.
The decoder tries successive fuel values and needs no access to
the bound, product, or selected indices. -/
theorem coding (d : Bits) :
    ∃ (S : Nat → Bits → Prop) (i j : Nat) (bound : Nat → Nat), i < j ∧
      (∀ c, Perfect (S c)) ∧ ∀ x : Point, (∀ c, S c (x c)) → ∀ n,
        U.decode (R.oracle x) i j n (bound n) = some (d n) ∧
        (∀ g b, U.decode (R.oracle x) i j n g = some b → b = d n) :=
  R.observations.perfectProduct d

end Readings
end Sacks

/-!
# From dense finite computations to the whole product

Correctness is needed on a diagonal which need not contain a generic
point. Here we assume only that every neighborhood admits selected
finite computations giving correct values on a requested input and on
an input of disagreement. This is one open requirement at a time.
-/


namespace Sacks

/-- A standard enumeration with bounded simulations has this property. -/
def Machine.Persistent (U : Machine) : Prop :=
  ∀ o e m t u a, t ≤ u → U.run o e m t = some a → U.run o e m u = some a

structure DenseReadings (L : Layout) (U : Machine) where
  oracle : Point → Twelve
  index : Point → Slot → Nat → Bool → Nat
  bottom : Point → Slot → Nat → Bool → Nat → Nat
  oracle_finite (s w) : ∃ n, ∀ x y, L.localNear s n x y →
    ∀ b, Agree w (oracle x s b) (oracle y s b)
  index_finite (s i) : ∃ n, ∀ x y, L.localNear s n x y →
    index x s i = index y s i
  bottom_finite (s i b m) : ∃ n, ∀ x y, Near n x y →
    bottom x s i b m = bottom y s i b m
  common (s i x) : L.Diag s i x → bottom x s i false = bottom x s i true
  finite_truth (s i x n m) : ∃ y k, Near n x y ∧
    bottom y s i false k ≠ bottom y s i true k ∧
    ∀ b, ∃ t, U.run (oracle y s b) (index y s i b) m t = some (bottom y s i b m) ∧
      U.run (oracle y s b) (index y s i b) k t = some (bottom y s i b k)

namespace DenseReadings

variable {L : Layout} {U : Machine} (D : DenseReadings L U)

theorem smaller {x y : Point} {N n : Nat} (h : Near N x y) (le : n ≤ N) : Near n x y :=
  fun c hc => (h c (by omega)).down le

theorem sound (pers : U.Persistent) (x : Point) (s : Slot) (i : Nat) (b : Bool)
    (m t a : Nat) (eq : U.run (D.oracle x s b) (D.index x s i b) m t = some a) :
    D.bottom x s i b m = a := by
  obtain ⟨w,usage⟩ := U.uses (D.index x s i b) (max m t)
  obtain ⟨n,read⟩ := D.oracle_finite s w
  obtain ⟨p,select⟩ := D.index_finite s i
  obtain ⟨q,value⟩ := D.bottom_finite s i b m
  obtain ⟨y,_,near,_,truth⟩ := D.finite_truth s i x (max n (max p q)) m
  have idxEq := select x y (fun c _ hc => smaller near (show p ≤ _ by omega) c hc)
  have outEq := value x y (smaller near (by omega))
  have agr := read x y (fun c _ hc => smaller near (show n ≤ _ by omega) c hc) b
  have usesEq := usage _ _ agr _ m t (Nat.le_refl _) (by omega) (by omega)
  have atY := usesEq.symm.trans eq
  rw [idxEq] at atY
  obtain ⟨u,trueAt,_⟩ := truth b
  have expected := pers _ _ _ _ _ _ (Nat.le_max_right t u) trueAt
  have actual := pers _ _ _ _ _ _ (Nat.le_max_left t u) atY
  exact outEq.trans (Option.some.inj (expected.symm.trans actual))

def readings (pers : U.Persistent) : Readings L U where
  oracle := D.oracle
  index := D.index
  bottom := D.bottom
  oracle_finite := D.oracle_finite
  index_finite := D.index_finite
  common := D.common
  sound := D.sound pers
  separated := by
    intro s i x n
    obtain ⟨y,k,near,diff,truth⟩ := D.finite_truth s i x n 0
    obtain ⟨t,_,h⟩ := truth false
    obtain ⟨u,_,g⟩ := truth true
    let B := max k (max t u)
    exact ⟨y,k,B,_,_,near,by unfold B; omega,
      pers _ _ _ _ B _ (by unfold B; omega) h,
      pers _ _ _ _ B _ (by unfold B; omega) g,diff⟩

/-- A version of the product coding theorem requiring only dense
finite correctness of the specified computations. -/
theorem coding (pers : U.Persistent) (d : Bits) :
    ∃ (S : Nat → Bits → Prop) (i j : Nat) (bound : Nat → Nat), i < j ∧
      (∀ c, Perfect (S c)) ∧ ∀ x : Point, (∀ c, S c (x c)) → ∀ n,
        U.decode (D.oracle x) i j n (bound n) = some (d n) ∧
        (∀ g b, U.decode (D.oracle x) i j n g = some b → b = d n) :=
  (D.readings pers).coding d

end DenseReadings
end Sacks

/-!
# Recovering coordinates of a continuous reading

The input hypothesis is exactly local variation in each requested
coordinate. The output is a product of perfect sets on which every
requested input prefix is determined by a bounded output prefix.
-/


namespace Sacks
namespace Recovery

/-- Here every coordinate may vary during every refinement. -/
def common : Layout where
  owner := fun _ => none
  mate := fun _ _ c => c
  flip := fun _ _ _ => rfl
  owns := fun _ _ _ ne => False.elim (ne rfl)
  disjoint := fun _ _ _ _ ne _ => False.elim (ne rfl)

def s0 := slot 0 false
def Cell (p : Box) (x y : Point) : Prop := ∀ c,
    Agree (p.atC c).h (x c) (y c)

theorem Cell.trans {p : Box} {x y z : Point} (a : Cell p x y) (b : Cell p y z) :
    Cell p x z := fun c => (a c).trans (b c)

theorem Cell.symm {p : Box} {x y : Point} (a : Cell p x y) :
    Cell p y x := fun c => (a c).symm

abbrev Local (p q : Box) := common.Local s0 p q
theorem local_cell {p q : Box} {x y : Point} (h : Local p q) (a : Cell p x y) :
    Cell q x y := by
  intro c
  rw [← h.heights]
  exact a c

/-- Two points can be used to prolong their respective leaves at
the same time if any leaves common to both ask for identical values. -/
def Compatible (p : Box) (x y : Point) : Prop :=
  ∀ c, Agree (p.atC c).h (x c) (y c) → x c = y c

theorem keep_point {p : Box} {x y : Point} (hx : p.mem x) (hy : p.mem y)
    (compat : Compatible p x y) (n : Nat) :
    (common.narrow s0 0 n p x hx).mem y := by
  intro c
  simp only [Layout.narrow]
  split
  · exact ⟨hy c,fun h => by rw [compat c h]; exact Agree.refl _ _⟩
  · exact hy c

theorem near_locked {p : Box} {x y : Point} {hx : p.mem x} {n : Nat}
    (z : (common.narrow s0 0 n p x hx).mem y) (a : Cell p x y) : Near n x y :=
  fun c hc => common.narrow_near z (fun d _ => a d) c (Or.inl rfl) hc

def Diff (E : Nat → Prop) (p : Box) (a b : Point) : Prop :=
  ∃ c, E c ∧ ¬ Agree (p.atC c).h (a c) (b c)

/-- If c is one of the distinguished coordinates then in any
neighborhood there is a variation supported on c alone changing F. -/
structure Essential (F : Point → Bits) (E : Nat → Prop) : Prop where
  finite : ∀ k, ∃ n, ∀ x y, Near n x y → Agree k (F x) (F y)
  varies : ∀ c, E c → ∀ x n, ∃ y z, Near n x y ∧ Near n x z ∧
    (∀ d, d ≠ c → y d = z d) ∧ F y ≠ F z

variable {F : Point → Bits} {E : Nat → Prop}

theorem Essential.witness (A : Essential F E) {p : Box} {a b : Point}
    (ha : p.mem a) (hb : p.mem b) (d : Diff E p a b) :
    ∃ x y, p.mem x ∧ p.mem y ∧ Cell p a x ∧ Cell p b y ∧
      Compatible p x y ∧ F x ≠ F y := by
  classical
  obtain ⟨c,hc,ne⟩ := d
  obtain ⟨n,openA⟩ := p.neighborhood a ha
  obtain ⟨x,z,nx,nz,same,apart⟩ := A.varies c hc a n
  obtain ⟨hx,ax⟩ := openA x nx
  obtain ⟨hz,az⟩ := openA z nz
  let y : Point := fun i => if Agree (p.atC i).h (a i) (b i) then x i else b i
  have hy : p.mem y := by
    intro i
    unfold y
    split
    · exact hx i
    · exact hb i
  have byc : Cell p b y := by
    intro i
    unfold y
    split
    · rename_i h
      exact (Agree.symm h).trans (ax i)
    · exact Agree.refl _ _
  have comp (w : Point) (aw : Cell p a w) (wx : ∀ i, i ≠ c → w i = x i) :
      Compatible p w y := by
    intro i shared
    have ab := ((aw i).trans shared).trans (byc i).symm
    have ic : i ≠ c := by
      intro eq
      subst i
      exact ne ab
    unfold y
    rw [if_pos ab]
    exact wx i ic
  by_cases eq : F x = F y
  · have ne' : F z ≠ F y := fun e => apart (eq.trans e.symm)
    exact ⟨z,y,hz,hy,az,byc,comp z az (fun i h => (same i h).symm),ne'⟩
  · exact ⟨x,y,hx,hy,ax,byc,comp x ax (fun _ _ => rfl),eq⟩

/-- Separate all values taken on two specified cells. -/
theorem Essential.separate (A : Essential F E) {p : Box} {a b : Point}
    (ha : p.mem a) (hb : p.mem b) (d : Diff E p a b) :
    ∃ q k, Local p q ∧ ∀ u v, q.mem u → q.mem v → Cell p a u → Cell p b v →
      ¬ Agree k (F u) (F v) := by
  obtain ⟨x,y,hx,hy,ax,byc,compat,apart⟩ := A.witness ha hb d
  have bit : ∃ i, F x i ≠ F y i := by
    apply Classical.byContradiction
    intro h
    exact apart (funext fun i => Classical.byContradiction (fun h' => h ⟨i,h'⟩))
  obtain ⟨i,ne⟩ := bit
  obtain ⟨n,modF⟩ := A.finite (i+1)
  let q := common.narrow s0 0 n p x hx
  have pq : Local p q := common.narrow_local ..
  have qy : q.mem y := keep_point hx hy compat n
  let r := common.narrow s0 0 n q y qy
  have qr : Local q r := common.narrow_local ..
  refine ⟨r,i+1,Layout.Local.trans common pq qr,?_⟩
  intro u v hu hv au bv eq
  have nx : Near n x u := near_locked (qr.push.sub _ hu) (ax.symm.trans au)
  have ny : Near n y v := near_locked hv (local_cell pq (byc.symm.trans bv))
  have ex := modF x u nx
  have ey := modF y v ny
  exact ne ((ex.trans (eq.trans ey.symm)) i (Nat.lt_succ_self _))

-- From individual cell pairs to a uniform bound.

def Works (F : Point → Bits) (E : Nat → Prop) (p q : Box)
    (pairs : List (Point × Point)) (k : Nat) : Prop :=
  ∀ pair ∈ pairs, Diff E p pair.1 pair.2 → ∀ x y, q.mem x → q.mem y →
    Cell p pair.1 x → Cell p pair.2 y → ¬ Agree k (F x) (F y)

theorem Essential.list (A : Essential F E) (p : Box) (pairs : List (Point × Point)) :
    ∃ q k, Local p q ∧ Works F E p q pairs k := by
  induction pairs with
  | nil => exact ⟨p,0,Layout.Local.refl ..,by simp [Works]⟩
  | cons pair rest ih =>
    obtain ⟨q,k,pq,wk⟩ := ih
    by_cases obs : ∃ x y, q.mem x ∧ q.mem y ∧ Cell p pair.1 x ∧ Cell p pair.2 y ∧
        Diff E p pair.1 pair.2
    · obtain ⟨x,y,hx,hy,ax,byc,c,hc,ne⟩ := obs
      have diff : Diff E q x y := by
        refine ⟨c,hc,?_⟩
        intro e
        rw [← pq.heights] at e
        exact ne ((ax c).trans (e.trans (byc c).symm))
      obtain ⟨r,m,qr,sep⟩ := A.separate hx hy diff
      refine ⟨r,max k m,Layout.Local.trans common pq qr,?_⟩
      intro e he d u v hu hv au bv agree
      rcases List.mem_cons.mp he with eq | g
      · subst e
        exact sep u v hu hv (local_cell pq (ax.symm.trans au))
          (local_cell pq (byc.symm.trans bv)) (agree.down (by omega))
      · exact wk e g d u v (qr.push.sub _ hu) (qr.push.sub _ hv) au bv (agree.down (by omega))
    · refine ⟨q,k,pq,?_⟩
      intro e he d u v hu hv au bv agree
      rcases List.mem_cons.mp he with eq | g
      · subst e
        exact obs ⟨u,v,hu,hv,au,bv,d⟩
      · exact wk e g d u v hu hv au bv agree

def Inverts (F : Point → Bits) (E : Nat → Prop) (p q : Box) (k : Nat) : Prop :=
  ∀ x y, q.mem x → q.mem y → Agree k (F x) (F y) →
    ∀ c, E c → Agree (p.atC c).h (x c) (y c)

theorem Essential.refine (A : Essential F E) (p : Box) :
    ∃ q k, Local p q ∧ Inverts F E p q k := by
  obtain ⟨seeds,cover⟩ := p.cover
  let pairs := seeds.flatMap (fun a => seeds.map fun b => (a,b))
  obtain ⟨q,k,pq,g⟩ := A.list p pairs
  refine ⟨q,k,pq,?_⟩
  intro x y hx hy eq c hc
  obtain ⟨a,ha,ax⟩ := cover x
  obtain ⟨b,hb,byc⟩ := cover y
  have h : (a,b) ∈ pairs :=
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  apply Classical.byContradiction
  intro no
  have diff : Diff E p a b := ⟨c,hc,fun ab =>
    no ((ax c).symm.trans (ab.trans (byc c)))⟩
  exact g (a,b) h diff x y hx hy ax byc eq

def Advance (F : Point → Bits) (E : Nat → Prop) (n : Nat) (p q : Box) : Prop :=
  p.Push q ∧ (∀ c, c ≤ n → (p.atC c).Grows (q.atC c) n) ∧
    ∃ k, Inverts F E p q k

theorem Essential.advance (A : Essential F E) (n : Nat) (p : Box) :
    ∃ q, Advance F E n p q := by
  obtain ⟨r,k,h,inv⟩ := A.refine p
  have push := common.next_push r n
  refine ⟨common.next r n,h.push.trans push,?_,k,?_⟩
  · intro c le
    have sc : common.scheduled n c := ⟨le,by simp [common]⟩
    exact Front.Grows.left (h.push c) (common.next_grow r n c sc)
  · intro x y hx hy
    exact inv x y (push.sub _ hx) (push.sub _ hy)

/-- On the resulting perfect product, each requested finite input
prefix can be recovered with a uniform finite bound on output use. -/
theorem Essential.recover (A : Essential F E) :
    ∃ S : Nat → Bits → Prop, (∀ c, Perfect (S c)) ∧
      ∀ c, E c → ∀ m, ∃ k, ∀ x y : Point,
        (∀ i, S i (x i)) → (∀ i, S i (y i)) → Agree k (F x) (F y) →
        Agree m (x c) (y c) := by
  let v : Nat → Box := Nat.rec (motive := fun _ => Box) Box.full
    (fun n p => Classical.choose (A.advance n p))
  have step (n : Nat) : Advance F E n (v n) (v (n+1)) :=
    Classical.choose_spec (A.advance n (v n))
  let S := fun c => Fusion.Limit (fun n => (v n).atC c)
  refine ⟨S,?_,?_⟩
  · intro c
    apply Fusion.perfect
    · exact fun n => (step n).1 c
    · intro m
      exact ⟨max c m,Nat.le_max_right ..,(step _).2.1 c (Nat.le_max_left ..)⟩
  · intro c hc m
    let n := max c m
    have high := ((step n).2.1 c (Nat.le_max_left ..)).1
    obtain ⟨k,inv⟩ := (step (n+1)).2.2
    refine ⟨k,?_⟩
    intro x y hx hy eq
    have e := inv x y (fun i => hx i (n+1+1)) (fun i => hy i (n+1+1)) eq c hc
    exact e.down (Nat.le_trans (Nat.le_max_right c m) (Nat.le_of_lt high))

end Recovery
end Sacks

/-!
# Choosing the predecessor set

The rows stand for a partition of the bottom indices into countably
many large sets. The abstract relation 'red' will be Turing reduction.
The predicate 'inside n' denotes the reals of the nth intermediate
model. These are assumptions on predicates, not a theory of forcing.
-/


namespace Sacks
namespace Rows

def Injective {I : Type} (f : Nat → I) : Prop :=
  ∀ i j, f i = f j → i = j

def Small {I : Type} (A : I → Prop) : Prop :=
  ∃ f : Nat → I, ∀ i, A i → ∃ m, f m = i

/-- One member of a cover indexed by D of a set I contains a sequence
of distinct elements. In the application the two sizes are at most
aleph-one and exactly aleph-two, respectively. -/
def Large (I D : Type) : Prop :=
  ∀ V : D → I → Prop, (∀ i, ∃ s, V s i) →
    ∃ s, ∃ f : Nat → I, Injective f ∧ ∀ k, V s (f k)

structure Data (I D : Type) where
  red : Bits → Bits → Prop
  x : Nat → I → Bits
  g : Nat → Bits
  inside : Nat → Bits → Prop
  sequenceIn : Nat → (Nat → Bits) → Prop
  decides : Nat → D → I → Prop
  large : Large I D
  omitted : ∀ n, ¬ inside n (g n)
  down : ∀ n a b, inside n b → red a b → inside n a
  arithmetic : ∀ n f, sequenceIn n f → ∀ b, inside n b →
    ∀ z : Bits, (∀ k, z k = true ↔ red (f k) b) → inside n z
  decide_cover : ∀ n i, inside n (x n i) → ∃ s, decides n s i
  list_decisions : ∀ n s,
    (∃ f : Nat → I, Injective f ∧ ∀ k, decides n s (f k)) →
    ∃ f : Nat → I, Injective f ∧ sequenceIn n (fun k => x n (f k))

namespace Data
variable {I D : Type} (R : Data I D)

theorem one (n : Nat) :
    ∃ A : I → Prop, Small A ∧
      ∀ b, (∀ i, R.red (R.x n i) b ↔ A i) → ¬ R.inside n b := by
  by_cases allin : ∀ i, R.inside n (R.x n i)
  · obtain ⟨s,h⟩ := R.large (R.decides n) (fun i => R.decide_cover n i (allin i))
    obtain ⟨f,inj,isin⟩ := R.list_decisions n s h
    let A := fun i => ∃ k, f k = i ∧ R.g n k = true
    refine ⟨A,⟨f,?_⟩,?_⟩
    · rintro i ⟨k,hk,_⟩
      exact ⟨k,hk⟩
    · intro b hb hbin
      apply R.omitted n
      apply R.arithmetic n _ isin b hbin
      intro k
      rw [hb]
      constructor
      · exact fun h => ⟨k,rfl,h⟩
      · rintro ⟨j,eq,h⟩
        have := inj j k eq
        subst j
        exact h
  · have ex : ∃ i, ¬ R.inside n (R.x n i) := by
      apply Classical.byContradiction
      intro h
      exact allin (fun i => Classical.byContradiction (fun hi => h ⟨i,hi⟩))
    obtain ⟨i,hi⟩ := ex
    refine ⟨fun j => i = j,⟨fun _ => i,fun _ eq => ⟨0,eq⟩⟩,?_⟩
    intro b hb hbin
    exact hi (R.down n _ _ hbin ((hb i).mpr rfl))

/-- A union over rows of countable sets is countable. Every real with
exactly the given predecessor pattern omits membership in every one
of the designated intermediate classes. -/
theorem chooseRows :
    ∃ A : Nat → I → Prop, (∀ n, Small (A n)) ∧
      ∀ b, (∀ n i, R.red (R.x n i) b ↔ A n i) → ∀ n, ¬ R.inside n b := by
  refine ⟨fun n => Classical.choose (R.one n),?_,?_⟩
  · intro n
    exact (Classical.choose_spec (R.one n)).1
  · intro b hb n
    exact (Classical.choose_spec (R.one n)).2 b (hb n)

end Data
end Rows
end Sacks


