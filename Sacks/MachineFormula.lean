import Sacks.Arith
import Sacks.Primitive

/-!
The explicit formula for Turing reducibility. All numbers, including
programs and words, are quantified inside the first-order sentence.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Syntax
open Fol bSet Encodable List.Vector
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def word (i : Nat) : Word := (Encodable.decode i).getD []

@[simp] theorem word_enc (w : Word) : word (encode w) = w := by simp [word]

theorem word_pr : Primrec word :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def pairOf (a : List.Vector Nat 2) : Nat := Nat.pair (a.get 0) (a.get 1)
def digit (b : Bool) (a : List.Vector Nat 2) : Bool :=
  decide ((word (a.get 0))[a.get 1]? = some b)
def accepts (b : Bool) (a : List.Vector Nat 4) : Bool :=
  raw (a.get 0) (a.get 1) b (word (a.get 2)) (a.get 3)

theorem get_pr {k} (i : Fin k) : Primrec (fun x : List.Vector Nat k => x.get i) :=
  Primrec.vector_get.comp Primrec.id (Primrec.const i)

theorem pairOf_pr : Primrec pairOf := pairPR.comp (get_pr 0) (get_pr 1)
theorem digit_pr (b : Bool) : Primrec (digit b) :=
  Primrec.eq.decide.comp
    (Primrec.list_getElem?.comp (word_pr.comp (get_pr 0)) (get_pr 1))
    (Primrec.const (some b))
theorem accepts_pr (b : Bool) : Primrec (accepts b) :=
  pr_raw (get_pr 0) (get_pr 1) (Primrec.const b)
    (word_pr.comp (get_pr 2)) (get_pr 3)

def predicate {k} {f : List.Vector Nat k → Bool} (h : Primrec f)
    (x : List.Vector (T n) k) : F n :=
  exN (bd_and (next zero) (formula
    ((Primrec.dom_finite Bool.toNat).comp h) (fun i => arg (x.get i))))

theorem pred_val {k} {f : List.Vector Nat k → Bool} (h : Primrec f)
    (v : Env B n) (x : List.Vector (T n) k) (y : List.Vector Nat k)
    (a : ∀ i, tm v (x.get i) = of_nat (y.get i)) :
    val v (predicate h x) = flag (f y = true) := by
  have z := (zero_has v).next
  have r := formula_correct ((Primrec.dom_finite Bool.toNat).comp h) (v:=v) (y:=y)
    (x:=fun i => arg (x.get i)) (fun i => arg_has (a i))
  unfold Has at z r
  simp only [predicate,val_exN,val_and,z,r]
  rw [sup_pick]
  cases f y <;> simp

def vpair {α : Type 1} (x y : α) := x ::ᵥ y ::ᵥ nil
def vfour {α : Type 1} (e m w k : α) := e ::ᵥ m ::ᵥ w ::ᵥ k ::ᵥ nil

def pairN (x y : T n) : NCode n :=
  formula pairOf_pr (fun i => arg ((vpair x y).get i))

theorem pairN_has {v : Env B n} {t u : T n} {a b : Nat}
    (x : tm v t = of_nat a) (y : tm v u = of_nat b) :
    Has v (pairN t u) (Nat.pair a b) := by
  apply formula_correct pairOf_pr (y:=a ::ᵥ b ::ᵥ nil)
  intro i
  apply arg_has
  match i with
  | ⟨0,_⟩ => exact x
  | ⟨1,_⟩ => exact y

def digitF (b : Bool) (w k : T n) : F n := predicate (digit_pr b) (vpair w k)
def rawF (b : Bool) (e m w k : T n) : F n :=
  predicate (accepts_pr b) (vfour e m w k)

theorem digitF_val (b : Bool) {v : Env B n} {w k : T n} {a i : Nat}
    (x : tm v w = of_nat a) (y : tm v k = of_nat i) :
    val v (digitF b w k) = flag ((word a)[i]? = some b) := by
  rw [digitF,pred_val _ _ _ (a ::ᵥ i ::ᵥ nil)]
  · change flag (decide ((word a)[i]? = some b) = true) = _
    simp only [decide_eq_true_eq]
  · intro j
    match j with
    | ⟨0,_⟩ => exact x
    | ⟨1,_⟩ => exact y

theorem rawF_val (b : Bool) {v : Env B n} {e m w k : T n} {i j l r : Nat}
    (he : tm v e = of_nat i) (hm : tm v m = of_nat j)
    (hw : tm v w = of_nat l) (hk : tm v k = of_nat r) :
    val v (rawF b e m w k) = flag (raw i j b (word l) r = true) := by
  apply pred_val (accepts_pr b) (y:=i ::ᵥ j ::ᵥ l ::ᵥ r ::ᵥ nil)
  intro a
  match a with
  | ⟨0,_⟩ => exact he
  | ⟨1,_⟩ => exact hm
  | ⟨2,_⟩ => exact hw
  | ⟨3,_⟩ => exact hk

def bitF (b : Bool) (i y : T n) : F n :=
  if b then mem' i y else bd_not (mem' i y)

theorem bitF_val (b : Bool) {v : Env B n} {i y : T n} {j : Nat} {x : RealB B}
    (hi : tm v i = of_nat j) (hy : tm v y = nomega x) :
    val v (bitF b i y) = lit (x j) b := by
  cases b <;> simp only [bitF,Bool.false_eq_true,if_true,if_false,val_mem,
    val_not,hi,hy,nat_bit,lit_true,lit_false]

def matchF (w y : T n) : F n :=
  forN (bd_and
    (bd_imp (digitF true (up w) v0) (bitF true v0 (up y)))
    (bd_imp (digitF false (up w) v0) (bitF false v0 (up y))))

theorem match_value (x : RealB B) (w : Word) :
    (⨅ i : Nat, ⨅ b : Bool, (flag (w[i]? = some b) ⇒ᵇ lit (x i) b)) = matchW x w := by
  apply ba_ext
  intro p
  simp only [le_iInf_iff,match_iff]
  constructor
  · intro g i hi
    apply mpB (g i _)
    rw [fill_at _ _ hi]
    exact flag_in (List.getElem?_eq_getElem hi)
  · intro g i b
    apply imp_intro
    intro q l qn v
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp (flag_out qn v)
    simpa only [fill_at _ _ hi] using l.trans (g i hi)

theorem matchF_val {v : Env B n} {w y : T n} {i : Nat} {x : RealB B}
    (hw : tm v w = of_nat i) (hy : tm v y = nomega x) :
    val v (matchF w y) = matchW x (word i) := by
  rw [matchF,val_forN,← match_value]
  apply iInf_congr
  intro j
  have w' : tm (num v j) (up w) = of_nat i := (tm_up _ _ _).trans hw
  have v' : tm (num v j) v0 = of_nat j := rfl
  have y' : tm (num v j) (up y) = nomega x := (tm_up _ _ _).trans hy
  rw [iInf_bool_eq,val_and,val_imp,val_imp,digitF_val _ w' v',digitF_val _ w' v',
    bitF_val _ v' y',bitF_val _ v' y']

def observeF (b : Bool) (e y m : T n) : F n :=
  exN (exN (bd_and (rawF b (up (up e)) (up (up m)) v1 v0)
    (matchF v1 (up (up y)))))

theorem observeF_val (b : Bool) {v : Env B n} {e y m : T n} {i j : Nat} {x : RealB B}
    (he : tm v e = of_nat i) (hy : tm v y = nomega x) (hm : tm v m = of_nat j) :
    val v (observeF b e y m) = hit i x j b := by
  let P (l k : Nat) := flag (raw i j b (word l) k = true) ⊓ matchW x (word l)
  have g : val v (observeF b e y m) = ⨆ l, ⨆ k, P l k := by
    simp only [observeF,val_exN]
    apply iSup_congr
    intro l
    apply iSup_congr
    intro k
    rw [val_and]
    apply congrArg₂ (· ⊓ ·)
    · exact rawF_val b (i:=i) (j:=j) (l:=l) (r:=k)
        (by simp only [num,tm_up,he]) (by simp only [num,tm_up,hm]) (by simp only [v1,num,tm_up,tm_v0]) rfl
    · exact matchF_val (i:=l) (x:=x) (by simp only [v1,num,tm_up,tm_v0]) (by simp only [num,tm_up,hy])
  rw [g]
  apply le_antisymm
  · refine iSup_le fun l => iSup_le fun k => ?_
    apply force_dense
    intro q t qn
    exact ⟨_,le_rfl,qn,hit_of (flag_out qn (t.trans inf_le_left)) (t.trans inf_le_right)⟩
  · apply force_dense
    intro q t qn
    obtain ⟨w,k,hk,r,u,rn,hr⟩ := pick_hit qn t
    refine ⟨_,u,rn,le_iSup_of_le (encode w) (le_iSup_of_le k ?_)⟩
    simp only [P,word_enc]
    exact le_inf (flag_in hk) hr

def redF (x y : T n) : F n :=
  exN (forN (bd_and
    (bi (bitF true v0 (up (up x))) (observeF true v1 (up (up y)) v0))
    (bi (bitF false v0 (up (up x))) (observeF false v1 (up (up y)) v0))))

theorem redF_val {v : Env B n} {x y : T n} {a b : RealB B}
    (hx : tm v x = nomega a) (hy : tm v y = nomega b) :
    val v (redF x y) = (a ≤ᵀᵇ b) := by
  simp only [redF,val_exN,val_forN,red,computes]
  apply iSup_congr
  intro e
  apply iInf_congr
  intro m
  have hx' : tm (num (num v e) m) (up (up x)) = nomega a := by simp only [num,tm_up,hx]
  have hy' : tm (num (num v e) m) (up (up y)) = nomega b := by simp only [num,tm_up,hy]
  have hi : tm (num (num v e) m) v1 = of_nat e := by simp only [num,v1,tm_up,tm_v0]
  have hj : tm (num (num v e) m) v0 = of_nat m := rfl
  rw [iInf_bool_eq,val_and,val_bi,val_bi,bitF_val _ hj hx',bitF_val _ hj hx',
    observeF_val _ hi hy' hj,observeF_val _ hi hy' hj]

end Sacks.Syntax
