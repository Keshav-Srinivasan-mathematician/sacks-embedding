import Sacks.Primitive
import Sacks.Boolean

/-!
Substitution of finitely many oracles. If each oracle is reducible to t
and a primitive recursive verifier computes x from the oracles, x is
reducible to t. The witnesses for the subcomputations can depend on the
Boolean condition. Only finitely many program indices need to be fixed.
-/
set_option autoImplicit false

namespace Sacks
open Encodable
variable {A I : Type} [Primcodable A] [Primcodable I] [Finite I]
variable {B : Type} [CompleteBooleanAlgebra B] {p q : B} {t x : RealB B}
  {y : I → RealB B}

def tape (v : List Word) (i : I) : Word := v.getD (encode i) []

theorem tapes_exist (f : I → Word) : ∃ w : List Word, ∀ i, tape w i = f i := by
  classical
  obtain ⟨n,b⟩ := Finite.exists_le (encode (α:=I))
  let g := Function.extend encode f (fun _ => [])
  refine ⟨(List.range (n+1)).map g,fun i => ?_⟩
  simp only [tape,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le (b i)),Option.map_some,Option.getD_some]
  exact encode_injective.extend_apply _ _ i

omit [Finite I] in
theorem pr_tape {v : A → List Word} {i : A → I} (hv : Primrec v) (hi : Primrec i) :
    Primrec (fun a => tape (v a) (i a)) :=
  (Primrec.list_getD ([] : Word)).comp hv (Primrec.encode.comp hi)

theorem pr_every {J : Type} [Primcodable J] {l : A → List J} {f : A → J → Bool}
    (hl : Primrec l) (hf : Primrec₂ f) : Primrec (fun a => (l a).all (f a)) := by
  simp only [List.all_eq_not_any_not]
  apply Primrec.not.comp
  apply pr_any hl
  exact Primrec₂.mk (Primrec.not.comp (hf.comp Primrec.fst Primrec.snd))

def verify (e : Nat) (w : Word) (m : Nat) (a : Bool) : Bool :=
  (List.range (w.length+1)).any fun l =>
    (List.range (w.length+1)).any fun k => raw e m a (start (fill w) l) k

theorem verify_iff {e m : Nat} {w : Word} {a : Bool} :
    verify e w m a = true ↔
      ∃ l ≤ w.length, ∃ k ≤ w.length, raw e m a (start (fill w) l) k = true := by
  simp [verify,List.any_eq_true]

theorem pr_verify {e m : A → Nat} {w : A → Word} {a : A → Bool}
    (he : Primrec e) (hw : Primrec w) (hm : Primrec m) (ha : Primrec a) :
    Primrec (fun j => verify (e j) (w j) (m j) (a j)) := by
  have h := Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hw))
  unfold verify
  apply pr_any h
  apply Primrec₂.mk
  apply pr_any (h.comp Primrec.fst)
  apply Primrec₂.mk
  exact pr_raw ((he.comp Primrec.fst).comp Primrec.fst)
    ((hm.comp Primrec.fst).comp Primrec.fst)
    ((ha.comp Primrec.fst).comp Primrec.fst)
    ((pr_start (hw.comp Primrec.fst) Primrec.snd).comp Primrec.fst) Primrec.snd

theorem verify_sound {w : Word} {e m : Nat} {a : Bool} (h : verify e w m a = true)
    (g : p ≤ matchW t w) : p ≤ hit e t m a := by
  obtain ⟨l,hl,k,_,hk⟩ := verify_iff.mp h
  exact hit_of hk (match_start.mpr fun i hi => match_iff.mp g i (hi.trans_le hl))

theorem verify_complete {e m : Nat} {a : Bool} (pn : p ≠ ⊥) (h : p ≤ hit e t m a) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ N, ∀ v : Word, N ≤ v.length →
      ∀ r ≤ q, r ≠ ⊥ → r ≤ matchW t v → verify e v m a = true := by
  obtain ⟨w,k,hk,q,l,qn,hq⟩ := pick_hit pn h
  refine ⟨_,l,qn,max w.length k,?_⟩
  intro v big r u rn hz
  have ag : Agree w.length (fill v) (fill w) :=
    fun i hi => unique_bit rn (match_iff.mp hz i (by omega))
      (u.trans (match_iff.mp hq i hi))
  exact verify_iff.mpr ⟨_,le_trans (le_max_left _ _) big,k,by omega,
    by rw [start_eq ag,start_fill]; exact hk⟩

def checkAll (keys : List I) (e : I → Nat) (w : Word) (v : List Word) : Bool :=
  keys.all fun i => (List.range (tape v i).length).all fun m =>
    verify (e i) w m (fill (tape v i) m)

theorem pr_checkAll {w : A → Word} {v : A → List Word}
    (keys : List I) (e : I → Nat) (hw : Primrec w) (hv : Primrec v) :
    Primrec (fun j => checkAll keys e (w j) (v j)) := by
  have ht := pr_tape (hv.comp (Primrec.fst (β:=I))) Primrec.snd
  unfold checkAll
  apply pr_every (Primrec.const _)
  apply Primrec₂.mk
  apply pr_every (Primrec.list_range.comp (Primrec.list_length.comp ht))
  apply Primrec₂.mk
  exact pr_verify (((Primrec.dom_finite e).comp Primrec.snd).comp Primrec.fst)
    ((hw.comp Primrec.fst).comp Primrec.fst) Primrec.snd
    ((Primrec.list_getD false).comp (ht.comp Primrec.fst) Primrec.snd)

omit [Finite I] in
theorem check_sound {w : Word} {v : List Word} {e : I → Nat} {keys : List I}
    (all : ∀ i, i ∈ keys) (prog : ∀ i, p ≤ computes (e i) (y i) t)
    (h : checkAll keys e w v = true) (g : p ≤ matchW t w) (i : I) :
    p ≤ matchW (y i) (tape v i) := by
  apply match_iff.mpr
  intro m hm
  have r := List.all_eq_true.mp (List.all_eq_true.mp h i (all i)) m (List.mem_range.mpr hm)
  exact (computes_iff.mp (prog i) m _ p le_rfl).mpr (verify_sound r g)

theorem check_complete (keys : List I) (e : I → Nat) (v : List Word)
    (pn : p ≠ ⊥) (prog : ∀ i, p ≤ computes (e i) (y i) t)
    (h : ∀ i, p ≤ matchW (y i) (tape v i)) :
    ∃ w, checkAll keys e w v = true ∧ ∃ q ≤ p, q ≠ ⊥ ∧ q ≤ matchW t w := by
  classical
  letI := Fintype.ofFinite I
  let J := Σ i : I, Fin (tape v i).length
  let Goal (j : J) (q : B) := ∃ N : Nat, ∀ w : Word, N ≤ w.length →
    ∀ r ≤ q, r ≠ ⊥ → r ≤ matchW t w →
    verify (e j.1) w j.2 (fill (tape v j.1) j.2) = true
  have down (j : J) (q r : B) (u : r ≤ q) (a : Goal j q) : Goal j r := by
    obtain ⟨N,f⟩ := a
    exact ⟨N,fun w b s l => f w b s (l.trans u)⟩
  have step (j : J) (q : B) (l : q ≤ p) (qn : q ≠ ⊥) :
      ∃ r ≤ q, r ≠ ⊥ ∧ Goal j r := by
    have g := (computes_iff.mp (prog j.1) j.2 _ q l).mp
      (l.trans (match_iff.mp (h j.1) j.2 j.2.isLt))
    exact verify_complete qn g
  obtain ⟨q,l,qn,d⟩ := finite_refine pn Goal down step
  unfold Goal at d
  choose N hN using d
  obtain ⟨k,hk⟩ := Finite.exists_le N
  obtain ⟨r,u,rn,o,ho⟩ := match_decide t qn k
  refine ⟨_,?_,r,u.trans l,rn,ho⟩
  apply List.all_eq_true.mpr
  intro i _
  apply List.all_eq_true.mpr
  intro m hm
  exact hN ⟨i,m,List.mem_range.mp hm⟩ _ (by simp only [start_length]; apply hk) r u rn ho

abbrev Report := Nat × Bool × List Word × Nat
def unpack (k : Nat) : List Word × Nat := (decode k).getD ([],0)

@[simp] theorem unpack_enc (v : List Word) (k : Nat) : unpack (encode (v,k)) = (v,k) := by
  simp [unpack]

theorem unpack_pr : Primrec unpack :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([],0))

structure Joint (p : B) (x : RealB B) (y : I → RealB B) (P : Report → Bool) : Prop where
  prim : Primrec P
  sound : ∀ n b v k, P (n,b,v,k) = true →
    ∀ q ≤ p, q ≠ ⊥ → (∀ i, q ≤ matchW (y i) (tape v i)) → q ≤ lit (x n) b
  total : ∀ n q, q ≤ p → q ≠ ⊥ → ∃ b v k, P (n,b,v,k) = true ∧
    ∃ r ≤ q, r ≠ ⊥ ∧ ∀ i, r ≤ matchW (y i) (tape v i)

theorem Joint.substitute {P : Report → Bool} (g : Joint p x y P)
    (h : ∀ i, p ≤ (y i ≤ᵀᵇ t)) : p ≤ (x ≤ᵀᵇ t) := by
  classical
  letI := Fintype.ofFinite I
  let keys := (Finset.univ : Finset I).toList
  have all : ∀ i, i ∈ keys := by simp [keys]
  apply force_dense
  intro q l qn
  have step (i : I) (u : B) (lu : u ≤ q) (un : u ≠ ⊥) :
      ∃ r ≤ u, r ≠ ⊥ ∧ ∃ e, r ≤ computes e (y i) t := by
    obtain ⟨e,r,lr,rn,he⟩ := pickB un (lu.trans (l.trans (h i)) :
      u ≤ ⨆ e, computes e (y i) t)
    exact ⟨_,lr,rn,_,he⟩
  obtain ⟨r,lr,rn,a⟩ := finite_refine qn
    (fun i u => ∃ e, u ≤ computes e (y i) t)
    (fun _ _ _ le h => by obtain ⟨e,h⟩ := h; exact ⟨_,le.trans h⟩) step
  choose e he using a
  let Q : Ticket → Bool := fun z =>
    P (z.1,z.2.1,(unpack z.2.2.2).1,(unpack z.2.2.2).2) &&
      checkAll keys e z.2.2.1 (unpack z.2.2.2).1
  have Qp : Primrec Q := by
    have hp : Primrec (fun z : Ticket => unpack z.2.2.2) :=
      unpack_pr.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.and.comp (g.prim.comp
      (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp hp).pair (Primrec.snd.comp hp)))))
      (pr_checkAll keys e (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp hp))
  refine ⟨r,lr,rn,red_of_PR Qp ?_ ?_⟩
  · intro n b w k h s ls sn hs
    obtain ⟨yes,c⟩ := Bool.and_eq_true_iff.mp h
    exact g.sound _ _ _ _ yes _ ((ls.trans lr).trans l) sn
      (check_sound all (fun i => ls.trans (he i)) c hs)
  · intro n s ls sn
    obtain ⟨b,v,k,yes,u,lu,un,hu⟩ := g.total n s ((ls.trans lr).trans l) sn
    obtain ⟨w,c,a,la,an,ha⟩ := check_complete keys e v un
      (fun i => (lu.trans ls).trans (he i)) hu
    exact ⟨b,w,encode (v,k),by simp only [Q,unpack_enc,yes,c,Bool.and_self],a,la.trans lu,an,ha⟩

/-- A standard simulation with two inputs specialized to the finite table
for coordinate recovery. An index is a triple of input, bit and word. -/
def tableQuery (r : Report) : Bool :=
  (tape r.2.2.1 true)[encode (r.1,r.2.1,tape r.2.2.1 false)]?.getD false

theorem tableQuery_pr : Primrec tableQuery := by
  have hp : Primrec (fun r : Report => r.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (pr_tape hp (Primrec.const true))
      (Primrec.encode.comp (Primrec.fst.pair
        ((Primrec.fst.comp Primrec.snd).pair (pr_tape hp (Primrec.const false))))))
    (Primrec.const false)

noncomputable def table (p : B) (x y : RealB B) : Bits := by
  classical
  exact fun k => match decode (α := Nat × Bool × Word) k with
  | none => false
  | some (n,b,w) => decide (p ⊓ matchW y w ≤ lit (x n) b)

theorem table_iff (n : Nat) (b : Bool) (w : Word) :
    table p x t (encode (n,b,w)) = true ↔ p ⊓ matchW t w ≤ lit (x n) b := by
  classical
  simp only [table,encodek,decide_eq_true_eq]

def CanRead (p : B) (x t : RealB B) : Prop :=
  ∀ n, ∃ m, ∀ o : Bits, ∃ b, p ⊓ matchW t (start o m) ≤ lit (x n) b

theorem table_joint (c : CanRead p x t) :
    Joint p x (fun b : Bool => if b then fixed (table p x t) else t) tableQuery := by
  refine ⟨tableQuery_pr,?_,?_⟩
  · intro n b v k yes q l qn h
    have ht := fixed_match qn (h true)
    let i := encode (n,b,tape v false)
    have a : fill (tape v true) i = true := by
      simpa only [fill,List.getD_eq_getElem?_getD] using yes
    have il : i < (tape v true).length := by
      by_contra! hi
      simp [fill,List.getD_eq_getElem?_getD,List.getElem?_eq_none hi] at a
    have good : table p x t i = true := by
      refine (start_at _ _ i il).symm.trans ?_
      rw [ht]; exact a
    exact (le_inf l (h false)).trans ((table_iff _ _ _).mp good)
  · intro n q l qn
    obtain ⟨m,hm⟩ := c n
    obtain ⟨r,k,rn,o,ho⟩ := match_decide t qn m
    obtain ⟨b,hb⟩ := hm o
    let i := encode (n,b,start o m)
    let d := table p x t
    let f : Bool → Word := fun a => if a then start d (i+1) else start o m
    obtain ⟨v,hv⟩ := tapes_exist f
    refine ⟨b,v,0,?_,r,k,rn,?_⟩
    · have di : d i = true := (table_iff _ _ _).mpr hb
      simp only [tableQuery,hv,f,if_true,Bool.false_eq_true,if_false]
      change ((start d (i+1))[i]?).getD false = true
      rw [← List.getD_eq_getElem?_getD]
      exact (start_at d _ i (Nat.lt_succ_self _)).trans di
    · intro b'
      rw [hv]
      cases b'
      · exact ho
      · exact match_start.mpr (fun _ _ => fixed_bit _)

theorem use_table (c : CanRead p x t) {u : RealB B} (ht : p ≤ (t ≤ᵀᵇ u))
    (hd : p ≤ (fixed (table p x t) ≤ᵀᵇ u)) : p ≤ (x ≤ᵀᵇ u) :=
  (table_joint c).substitute fun b => by cases b; exact ht; exact hd

end Sacks

namespace Sacks
open Encodable
variable {B : Type} [CompleteBooleanAlgebra B] {p q : B} {t x : RealB B}

def channels : List Channel :=
  [((0,false),false),((0,false),true),((0,true),false),((0,true),true),
   ((1,false),false),((1,false),true),((1,true),false),((1,true),true),
   ((2,false),false),((2,false),true),((2,true),false),((2,true),true)]

theorem mem_channels (c : Channel) : c ∈ channels := by
  have : ∀ i : Fin 3, ∀ b d : Bool, ((i,b),d) ∈ channels := by decide
  exact this _ _ _

def decoded (i j : Nat) (z : Report) : Bool :=
  (channels.all fun c =>
    decide (z.2.2.2 ≤ (tape z.2.2.1 c).length)) &&
  decide (enumeration.decode (tapes z.2.2.1) i j z.1 z.2.2.2 = some z.2.1)

theorem pr_decoded (i j : Nat) : Primrec (decoded i j) := by
  have l : Primrec (fun z : Report => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have k : Primrec (fun z : Report => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.and.comp (pr_every (Primrec.const _) (Primrec₂.mk
    (Primrec.nat_le.decide.comp (k.comp Primrec.fst)
      (Primrec.list_length.comp (pr_tape (l.comp Primrec.fst) Primrec.snd)))))
    (Primrec.eq.decide.comp (pr_decode i j l k Primrec.fst)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)))

theorem decoded_iff (i j n : Nat) (b : Bool) (v : List Word) (k : Nat) :
    decoded i j (n,b,v,k) = true ↔ (∀ c : Channel, k ≤ (tape v c).length) ∧
      enumeration.decode (tapes v) i j n k = some b := by
  simp only [decoded,Bool.and_eq_true,List.all_eq_true,mem_channels,forall_true_left,decide_eq_true_eq]

def Decodes (p : B) (y : Channel → RealB B) (d : Bits) (i j : Nat) : Prop :=
  ∀ n, ∃ k, ∀ q ≤ p, q ≠ ⊥ → ∀ o : Twelve,
    (∀ c : Channel, q ≤ matchW (y c) (start (o c.1 c.2) k)) →
    enumeration.decode o i j n k = some (d n)

theorem joint_decide {I : Type} [Finite I] (y : I → RealB B) (qn : q ≠ ⊥) (k : Nat) :
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ f : I → Bits, ∀ i, r ≤ matchW (y i) (start (f i) k) := by
  obtain ⟨r,l,rn,a⟩ := finite_refine qn
    (fun i b => ∃ o, b ≤ matchW (y i) (start o k))
    (fun _ _ _ h g => by obtain ⟨o,g⟩ := g; exact ⟨o,h.trans g⟩)
    (fun i _ _ gn => match_decide (y i) gn k)
  choose f hf using a
  exact ⟨_,l,rn,f,hf⟩

theorem decodes_joint {y : Channel → RealB B} {d : Bits} {i j : Nat} (h : Decodes p y d i j) :
    Joint p (fixed d) y (decoded i j) := by
  refine ⟨pr_decoded i j,?_,?_⟩
  · intro n b v u yes q l qn w
    obtain ⟨size,val⟩ := (decoded_iff i j n b v u).mp yes
    obtain ⟨k,hk⟩ := h n
    obtain ⟨r,t,rn,f,hf⟩ := joint_decide y qn k
    let o : Twelve := fun s b => f (s,b)
    have trueK := hk r (t.trans l) rn o hf
    obtain ⟨s,a,sn,g,hg⟩ := joint_decide y rn (max k u)
    let o' : Twelve := fun s b => g (s,b)
    have eq1 : ∀ s b, Agree k (o s b) (o' s b) :=
      fun s b n hn => unique_bit sn (a.trans (match_start.mp (hf (s,b)) n hn))
        (match_start.mp (hg (s,b)) n (by omega))
    have eq2 : ∀ s b, Agree u (tapes v s b) (o' s b) :=
      fun s b n hn => unique_bit sn ((a.trans t).trans
        (match_iff.mp (w (s,b)) n (hn.trans_le (size _))))
        (match_start.mp (hg (s,b)) n (by omega))
    rw [decoder_use eq1] at trueK
    rw [decoder_use eq2] at val
    have ok := Arena.stable_bit (e:=checkTime (enumeration.first o'))
      trueK (le_max_left k u)
    have ok' := Arena.stable_bit (e:=checkTime (enumeration.first o'))
      val (le_max_right k u)
    have eb := Option.some.inj (ok'.symm.trans ok)
    rw [eb]; exact fixed_bit _
  · intro n q l qn
    obtain ⟨k,hk⟩ := h n
    obtain ⟨r,t,rn,f,hf⟩ := joint_decide y qn k
    obtain ⟨v,hv⟩ := tapes_exist (fun c => start (f c) k)
    have h0 (c : Channel) : r ≤ matchW (y c) (tape v c) := by rw [hv]; exact hf _
    refine ⟨d n,v,k,(decoded_iff ..).mpr ⟨?_,?_⟩,r,t,rn,h0⟩
    · intro c; simp [hv]
    · apply hk r (t.trans l) rn
      intro c
      have hs : (tape v c).length = k := by simp [hv]
      apply match_start.mpr
      exact fun n hn => match_iff.mp (h0 c) n (by omega)

theorem Decodes.reduces {y : Channel → RealB B} {d : Bits} {i j : Nat}
    (h : Decodes p y d i j) (u : ∀ c, p ≤ (y c ≤ᵀᵇ t)) :
    p ≤ (fixed d ≤ᵀᵇ t) := (decodes_joint h).substitute u

end Sacks
