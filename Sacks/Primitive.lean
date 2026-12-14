import Sacks.Programs

/-!
Bounded simulation and the twelve-oracle decoder are primitive recursive on
finite data. We keep the input words as lists and use `fill` to pad by zeros.
-/

set_option autoImplicit false
namespace Sacks
open Encodable

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem pr_any {l : A → List B} {f : A → B → Bool}
    (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).any (f a)) := by
  have hp : Primrec₂ (fun a (p : B × Bool) => f a p.1 || p.2) :=
    Primrec₂.mk (Primrec.or.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr hl (Primrec.const false) hp).of_eq
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => simp only [List.foldr_cons,List.any_cons,ih]

theorem pr_if {g : A → Bool} {f h : A → B}
    (hg : Primrec g) (hf : Primrec f) (hh : Primrec h) :
    Primrec (fun a => if g a then f a else h a) :=
  Primrec.ite (Primrec.eq.comp hg (Primrec.const true)) hf hh

theorem pr_raw {e m : A → Nat} {b : A → Bool} {w : A → Word} {k : A → Nat}
    (he : Primrec e) (hm : Primrec m) (hb : Primrec b) (hw : Primrec w) (hk : Primrec k) :
    Primrec (fun a => raw (e a) (m a) (b a) (w a) (k a)) :=
  raw_prim.comp (he.pair (hm.pair (hb.pair (hw.pair hk))))

theorem pr_start {w : A → Word} {n : A → Nat} (hw : Primrec w) (hn : Primrec n) :
    Primrec (fun a => start (fill (w a)) (n a)) :=
  Primrec.list_map (Primrec.list_range.comp hn)
    (Primrec₂.mk ((Primrec.list_getD false).comp (hw.comp Primrec.fst) Primrec.snd))

theorem pr_ask {w : A → Word} {e m t : A → Nat}
    (hw : Primrec w) (he : Primrec e) (hm : Primrec m) (ht : Primrec t) :
    Primrec (fun a => ask (fill (w a)) (e a) (m a) (t a)) := by
  let p (b : Bool) := pr_raw he hm (Primrec.const b)
    (pr_start hw (Primrec.fst.comp (Primrec.unpair.comp ht)))
    (Primrec.snd.comp (Primrec.unpair.comp ht))
  exact pr_if (p false) (Primrec.const _) (pr_if (p true) (Primrec.const _) (Primrec.const _))

theorem pr_sim {w : A → Word} {e m t : A → Nat}
    (hw : Primrec w) (he : Primrec e) (hm : Primrec m) (ht : Primrec t) :
    Primrec (fun a => simulate (fill (w a)) (e a) (m a) (t a)) := by
  have hs : Primrec₂ (fun a (p : Nat × Option Nat) =>
      p.2 <|> ask (fill (w a)) (e a) (m a) p.1) :=
    Primrec₂.mk (Primrec.option_orElse.comp (Primrec.snd.comp Primrec.snd)
      (pr_ask (hw.comp Primrec.fst) (he.comp Primrec.fst)
              (hm.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
  exact Primrec.nat_rec' ht (Primrec.const none) hs

theorem pr_clash : Primrec₂ Machine.clash := by
  have h : Primrec (fun p : Option Nat × Option Nat =>
      decide ((p.1.getD 0) = (p.2.getD 0))) :=
    Primrec.eq.decide.comp
      (Primrec.option_getD.comp Primrec.fst (Primrec.const _))
      (Primrec.option_getD.comp Primrec.snd (Primrec.const _))
  apply Primrec₂.mk
  apply (Primrec.and.comp (Primrec.and.comp (Primrec.option_isSome.comp Primrec.fst)
    (Primrec.option_isSome.comp Primrec.snd)) (Primrec.not.comp h)).of_eq
  rintro ⟨_|x,_|y⟩ <;> simp [Machine.clash]

theorem pr_programs : Primrec programs := by
  apply Primrec.list_flatMap
  · exact Primrec.list_range.comp Primrec.succ
  · apply Primrec₂.mk
    apply Primrec.list_map
    · exact Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)
    · exact Primrec₂.mk ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)

theorem pr_slot : Primrec₂ slot := by
  apply Primrec₂.mk
  unfold slot
  refine Primrec.pair ?_ Primrec.snd
  exact Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 3))

abbrev Channel := Slot × Bool

def tapes (l : List Word) : Twelve :=
  fun s b => fill (l.getD (encode (s,b)) [])

theorem pr_seen {l : A → List Word} {s : A → Slot} {p : A → Programs} {t : A → Nat}
    (hl : Primrec l) (hs : Primrec s) (hp : Primrec p) (ht : Primrec t) :
    Primrec (fun a => enumeration.seen (tapes (l a)) (s a) (p a) (t a)) := by
  unfold Machine.seen
  apply pr_any (Primrec.list_range.comp (Primrec.succ.comp ht))
  apply Primrec₂.mk
  have h (b : Bool) := ((Primrec.list_getD ([] : Word)).comp hl
    (Primrec.encode.comp (hs.pair (Primrec.const b)))).comp (Primrec.fst (β:=Nat))
  exact pr_clash.comp (pr_sim (h false) (Primrec.fst.comp (hp.comp Primrec.fst))
      Primrec.snd (ht.comp Primrec.fst))
    (pr_sim (h true) (Primrec.snd.comp (hp.comp Primrec.fst))
      Primrec.snd (ht.comp Primrec.fst))

theorem pr_first {l : A → List Word} {s : A → Slot} {p : A → Programs} {t : A → Nat}
    (hl : Primrec l) (hs : Primrec s) (hp : Primrec p) (ht : Primrec t) :
    Primrec (fun a => enumeration.first (tapes (l a)) (s a) (p a) (t a)) := by
  unfold Machine.first
  apply Primrec.and.comp (pr_seen hl hs hp ht)
  apply Primrec.not.comp
  apply pr_any (Primrec.list_range.comp ht)
  exact Primrec₂.mk (pr_seen (hl.comp Primrec.fst) (hs.comp Primrec.fst)
    (hp.comp Primrec.fst) Primrec.snd)

def trig (l : List Word) := checkTime (enumeration.first (tapes l))

theorem pr_trig {l : A → List Word} {s : A → Slot} {k t : A → Nat}
    (hl : Primrec l) (hs : Primrec s) (hk : Primrec k) (ht : Primrec t) :
    Primrec (fun a => trig (l a) (s a) (k a) (t a)) := by
  unfold trig checkTime
  apply pr_any (pr_programs.comp hk)
  exact Primrec₂.mk (pr_first (hl.comp Primrec.fst) (hs.comp Primrec.fst)
    Primrec.snd (ht.comp Primrec.fst))

def turn (l : List Word) (n k prev : Nat) (t : Nat) : Option (Nat × Bool) :=
  if prev < t+1 then
    if trig l (slot n false) k (t+1) then some (t+1,false)
    else if trig l (slot n true) k (t+1) then some (t+1,true)
    else none
  else none

theorem pr_turn {l : A → List Word} {n k prev t : A → Nat}
    (hl : Primrec l) (hn : Primrec n) (hk : Primrec k) (hp : Primrec prev) (ht : Primrec t) :
    Primrec (fun a => turn (l a) (n a) (k a) (prev a) (t a)) := by
  have h1 := Primrec.succ.comp ht
  let hit (b : Bool) := pr_trig hl (pr_slot.comp hn (Primrec.const b)) hk h1
  let val (b : Bool) := Primrec.option_some.comp (h1.pair (Primrec.const b))
  exact Primrec.ite (Primrec.nat_lt.comp hp h1)
    (pr_if (hit false) (val false)
      (pr_if (hit true) (val true) (Primrec.const none))) (Primrec.const none)

theorem pr_scan {l : A → List Word} {n k prev fuel : A → Nat}
    (hl : Primrec l) (hn : Primrec n) (hk : Primrec k) (hp : Primrec prev)
    (hf : Primrec fuel) :
    Primrec (fun a => scan (signal (trig (l a)) (n a) (k a)) (prev a) (fuel a)) := by
  have h : Primrec₂ (fun a (p : Nat × Option (Nat × Bool)) =>
      p.2 <|> turn (l a) (n a) (k a) (prev a) p.1) :=
    Primrec₂.mk (Primrec.option_orElse.comp (Primrec.snd.comp Primrec.snd)
      (pr_turn (hl.comp Primrec.fst) (hn.comp Primrec.fst) (hk.comp Primrec.fst)
        (hp.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
  apply (Primrec.nat_rec' hf (Primrec.const none) h).of_eq
  intro a
  induction fuel a with
  | zero => rfl
  | succ t ih =>
    refine (congrArg (fun z => z <|> turn (l a) (n a) (k a) (prev a) t) ih).trans ?_
    rw [scan]
    cases scan (signal (trig (l a)) (n a) (k a)) (prev a) t <;> rfl

abbrev Record := Nat × Nat × Bool

def playStep (l : List Word) (f n : Nat) (p : Record) : Option Record :=
  (scan (signal (trig l) n p.1) p.2.1 f).bind fun s =>
    some (p.2.1,s)

theorem pr_playStep {l : A → List Word} {f n : A → Nat} {p : A → Record}
    (hl : Primrec l) (hf : Primrec f) (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun a => playStep (l a) (f a) (n a) (p a)) := by
  have h := Primrec.fst.comp (Primrec.snd.comp hp)
  exact Primrec.option_bind (pr_scan hl hn (Primrec.fst.comp hp) h hf)
    (Primrec₂.mk (Primrec.option_some.comp ((h.comp Primrec.fst).pair Primrec.snd)))

theorem pr_play (i j : Nat) {l : A → List Word} {f n : A → Nat}
    (hl : Primrec l) (hf : Primrec f) (hn : Primrec n) :
    Primrec (fun a => play (trig (l a)) i j (f a) (n a)) := by
  have h : Primrec₂ (fun a (p : Nat × Option Record) =>
      p.2.bind (playStep (l a) (f a) p.1)) := by
    apply Primrec₂.mk
    apply Primrec.option_bind (Primrec.snd.comp Primrec.snd)
    exact Primrec₂.mk (pr_playStep ((hl.comp Primrec.fst).comp Primrec.fst)
      ((hf.comp Primrec.fst).comp Primrec.fst)
      ((Primrec.fst.comp Primrec.snd).comp Primrec.fst) Primrec.snd)
  apply (Primrec.nat_rec' hn (Primrec.const (some (i,j,false))) h).of_eq
  intro a
  induction n a with
  | zero => rfl
  | succ t ih =>
    refine (congrArg (fun z => z.bind (playStep (l a) (f a) t)) ih).trans ?_
    rw [play]
    rfl

theorem pr_decode (i j : Nat) {l : A → List Word} {f n : A → Nat}
    (hl : Primrec l) (hf : Primrec f) (hn : Primrec n) :
    Primrec (fun a => enumeration.decode (tapes (l a)) i j (n a) (f a)) :=
  Primrec.option_bind (pr_play i j hl hf (Primrec.succ.comp hn))
    (Primrec₂.mk (Primrec.option_some.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

end Sacks

namespace Sacks

theorem read_ext {T T' : Trace} {fuel : Nat}
    (h : ∀ s k t, t ≤ fuel → T s k t = T' s k t) (i j n : Nat) :
    readBit T i j n fuel = readBit T' i j n fuel := by
  have scanEq (m k prev t : Nat) (ht : t ≤ fuel) :
      scan (signal T m k) prev t = scan (signal T' m k) prev t := by
    induction t with
    | zero => simp only [scan]
    | succ t ih =>
      rw [scan,scan,ih (by omega)]
      simp only [signal,h _ _ _ ht]
      split <;> rfl
  have playEq (r : Nat) : play T i j fuel r = play T' i j fuel r := by
    induction r with
    | zero => simp only [play]
    | succ r ih =>
      rw [play,play,ih]
      simp only [scanEq _ _ _ _ (le_refl fuel)]
  unfold readBit
  rw [playEq]

/-- All oracle uses of this particular bounded decoder are below its fuel. -/
theorem decoder_use {o o' : Twelve} {fuel : Nat}
    (h : ∀ s b, Agree fuel (o s b) (o' s b)) (i j n : Nat) :
    enumeration.decode o i j n fuel = enumeration.decode o' i j n fuel := by
  have trigEq (s : Slot) (k t : Nat) (ht : t ≤ fuel) :
      checkTime (enumeration.first o) s k t = checkTime (enumeration.first o') s k t := by
    apply List.any_congr rfl
    intro f
    exact enumeration.compare_seen (K:=max f.1 f.2) (H:=fuel)
      (fun b e m _ _ _ le => sim_use _ _ ((h s b).down le) e m)
      ⟨Nat.le_max_left ..,Nat.le_max_right ..⟩ ht
  exact read_ext trigEq i j n

theorem pairPR : Primrec₂ Nat.pair :=
  Primrec₂.mk (Primrec.encode (α:=Nat × Nat))

end Sacks
