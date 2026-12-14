import Sacks.Syntax

/-!
Internalization of primitive recursion in first-order ZFC. The output
of the construction is a genuine bounded formula in the language of
set theory. An arithmetic graph denotes exactly the graph of the
corresponding function on the standard names of natural numbers.

We use mathlib's finite-arity presentation of primitive recursion. The
recursion clause is expressed by membership in all sets of ordered pairs
containing the base case and closed under the step. The attaining graph
is itself a Boolean name, so the clause gives equality in both directions.
-/

set_option autoImplicit false
noncomputable section
namespace Sacks.Syntax

open Fol bSet
open scoped Flypitch
variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def flag (P : Prop) : B := by classical exact if P then ⊤ else ⊥
@[simp] theorem flag_yes {P : Prop} (h : P) : (flag P : B) = ⊤ := by
  classical simp [flag,h]
@[simp] theorem flag_no {P : Prop} (h : ¬P) : (flag P : B) = ⊥ := by
  classical simp [flag,h]

theorem flag_out {P : Prop} {p : B} (n : p ≠ ⊥) (h : p ≤ flag P) : P := by
  by_contra v
  rw [flag_no v] at h
  exact n (bot_unique h)

theorem flag_in {P : Prop} {p : B} (h : P) : p ≤ flag P := le_top.trans (flag_yes h).ge

theorem flag_nat (i j : Nat) : ((of_nat i : bSet B) =ᴮ of_nat j) = flag (i = j) := by
  by_cases h : i = j
  · subst j; rw [bv_eq_refl,flag_yes rfl]
  · rw [of_nat_inj' h,flag_no h]

theorem sup_pick {α : Type} (a : α) (f : α → B) :
    (⨆ i, flag (i = a) ⊓ f i) = f a := by
  apply le_antisymm
  · apply iSup_le; intro i
    by_cases h : i = a
    · subst i; exact inf_le_right
    · rw [flag_no h,bot_inf_eq]; exact bot_le
  · exact le_iSup_of_le a (le_inf (flag_in rfl) le_rfl)

theorem inf_pick {α : Type} (a : α) (f : α → B) :
    (⨅ i, (flag (i = a) ⇒ᵇ f i)) = f a := by
  apply le_antisymm
  · exact iInf_le_of_le a (mpB le_rfl (flag_in rfl))
  · apply le_iInf; intro i
    apply imp_intro
    intro p l np h
    rw [flag_out np h]; exact l

abbrev NCode (n : Nat) := F (n+1)
/-- The outermost free variable denotes the output number. -/
def Has (v : Env B n) (t : NCode n) (k : Nat) : Prop :=
  ∀ i, val (num v i) t = flag (i = k)

def arg (t : T n) : NCode n := bd_equal v0 (up t)
def zero : NCode n := arg ∅'
def liftN (t : NCode n) : NCode (n+1) := t ↑ᶠᵇ' 1 # 1
def v1 : T (n+2) := up v0
def v2 : T (n+3) := up v1
def v3 : T (n+4) := up v2
def v4 : T (n+5) := up v3
def v5 : T (n+6) := up v4

theorem arg_has {v : Env B n} {t : T n} {k : Nat} (h : tm v t = of_nat k) :
    Has v (arg t) k := by
  intro i
  simp only [arg,num,val_eq,tm_v0,tm_up,h,flag_nat]

theorem zero_has (v : Env B n) : Has v zero 0 :=
  arg_has (t:=∅') (by rw [tm_zero]; exact check_empty_eq_empty.symm)

theorem Has.lift {v : Env B n} {t : NCode n} {k : Nat}
    (h : Has v t k) (x : bSet B) : Has (push v x) (liftN t) k := by
  intro i
  refine Eq.trans ?_ (h i)
  exact boolean_realize_bounded_formula_insert_lift (S:=V B) (num v i)
    x 1 (by omega) t DVec.nil

theorem Has.weaken {v : Env B n} {t : NCode n} {k : Nat}
    (h : Has v t k) (j : Nat) : Has (num v j) (liftN t) k :=
  h.lift (of_nat j)

def successor (x y : T n) : F n :=
  bd_all (bi (mem' v0 (up y)) (bd_or (bd_equal v0 (up x)) (mem' v0 (up x))))

theorem insert1_formula (z x : bSet B) :
    (z ∈ᴮ bSet.insert1 x x) = ((z =ᴮ x) ⊔ (z ∈ᴮ x)) := mem_insert1

theorem val_successor (v : Env B n) (x y : T n) :
    val v (successor x y) = (tm v y =ᴮ bSet.succ (tm v x)) := by
  simp only [successor,val_all,val_bi,val_mem,tm_v0,tm_up,val_or,val_eq]
  simp only [bSet.succ]
  apply le_antisymm
  · refine le_trans ?_ (bSet_axiom_of_extensionality _ _)
    apply le_iInf
    intro z
    rw [insert1_formula]
    exact iInf_le _ z
  · apply le_iInf
    intro z
    rw [← mem_insert1]
    apply iff_iff.mpr
    intro p e
    have a : p ≤ (z =ᴮ z) := by rw [bv_eq_refl]; exact le_top
    exact ⟨mem_congr a e,mem_congr a (bv_symm e)⟩

def next (t : NCode n) : NCode n := exN (bd_and (liftN t) (successor v0 v1))

theorem Has.next {v : Env B n} {t : NCode n} {k : Nat} (h : Has v t k) :
    Has v (next t) (k+1) := by
  intro i
  rw [Sacks.Syntax.next,val_exN]
  have g := h.weaken i
  unfold Has at g
  simp only [val_and,g]
  rw [sup_pick]
  simp only [val_successor,v1,num,tm_v0,tm_up]
  rw [← check_succ_eq_succ_check,flag_nat]

def factPair (u v w : T n) : F n := mem' (pair' u v) w

def inGraph (s : bSet B) (k m : Nat) : B :=
  (pair (of_nat k) (of_nat m) ∈ᴮ s)

def functionGraph (f : Nat → Nat) : bSet B :=
  bSet.mk Nat (fun i => pair (of_nat i) (of_nat (f i))) fun _ => ⊤

theorem inGraph_spec (f : Nat → Nat) (k m : Nat) :
    (inGraph (functionGraph f) k m : B) = flag (m = f k) := by
  rw [inGraph,mem_unfold]
  apply le_antisymm
  · apply iSup_le
    intro j
    change ⊤ ⊓ (pair (of_nat k) (of_nat m) =ᴮ pair (of_nat j) (of_nat (f j))) ≤ _
    rw [top_inf_eq]
    apply force_dense
    intro q hq qn
    obtain ⟨u,v⟩ := pair_eq_pair_iff.mp hq
    rw [flag_nat] at u v
    rw [flag_out qn u]
    exact ⟨q,le_rfl,qn,v⟩
  · refine le_iSup_of_le k (le_inf le_top ?_)
    apply pair_eq_pair_iff.mpr
    exact ⟨by rw [bv_eq_refl]; exact le_top,(flag_nat _ _).ge⟩

/-- Insert a new parameter after the two input numbers of a step expression. -/
def liftStep (g : NCode (n+2)) : NCode (n+1+2) := g ↑ᶠᵇ' 1 # 3

theorem step_up {v : Env B n} {g : NCode (n+2)} {i j k : Nat}
    (h : Has (num (num v i) j) g k) (s : bSet B) :
    Has (num (num (push v s) i) j) (liftStep g) k := by
  intro a
  refine Eq.trans ?_ (h a)
  exact boolean_realize_bounded_formula_insert_lift (S:=V B) (num (num (num v i) j) a)
    s 3 (by omega) g DVec.nil

/-- A set contains the base pair. The two additional parameters are the
target and the proposed closed set. -/
def seed (f : NCode n) : F (n+2) :=
  forN (bd_imp (liftN (liftN f)) (factPair ∅' v0 v1))

def closedStep (g : NCode (n+2)) : F (n+2) :=
  forN (forN (forN (bd_imp (liftStep (liftStep g))
    (bd_imp (factPair v2 v1 v3)
      (forN (bd_imp (successor v3 v0) (factPair v0 v1 v4)))))))

def goalPair (k : NCode n) : F (n+2) :=
  forN (bd_imp (liftN (liftN k)) (factPair v0 v2 v1))

def iterate (k f : NCode n) (g : NCode (n+2)) : NCode n :=
  bd_all (bd_imp (bd_and (seed f) (closedStep g)) (goalPair k))

theorem seed_eq {v : Env B n} {f : NCode n} {m : Nat} (h : Has v f m)
    (a : Nat) (s : bSet B) :
    val (push (num v a) s) (seed f) = inGraph s 0 m := by
  have u := (h.weaken a).lift s
  unfold Has at u
  rw [seed,val_forN]
  simp only [val_imp,u]
  rw [inf_pick]
  simp only [factPair,val_mem,tm_pair,tm_zero,v1,tm_up,num,tm_v0,inGraph]
  exact congrArg (fun z => pair z (of_nat m) ∈ᴮ s) check_empty_eq_empty.symm

theorem goal_eq {v : Env B n} {f : NCode n} {m : Nat} (h : Has v f m)
    (a : Nat) (s : bSet B) :
    val (push (num v a) s) (goalPair f) = inGraph s m a := by
  have u := (h.weaken a).lift s
  unfold Has at u
  rw [goalPair,val_forN]
  simp only [val_imp,u]
  rw [inf_pick]
  simp only [factPair,val_mem,tm_pair,v2,v1,tm_up,num,tm_v0,inGraph]

def closedValue (g : Nat → Nat → Nat) (s : bSet B) : B :=
  ⨅ i, ⨅ j, (inGraph s i j ⇒ᵇ inGraph s (i+1) (g i j))

theorem step_eq {v : Env B n} {G : NCode (n+2)} {g : Nat → Nat → Nat}
    (h : ∀ i j, Has (num (num v i) j) G (g i j)) (a : Nat) (s : bSet B) :
    val (push (num v a) s) (closedStep G) = closedValue g s := by
  simp only [closedStep,val_forN,closedValue]
  apply iInf_congr
  intro i
  apply iInf_congr
  intro j
  have u := step_up (step_up (h i j) (of_nat a)) s
  unfold Has at u
  simp only [num] at u ⊢
  simp only [val_imp,u]
  rw [inf_pick]
  simp only [val_forN,val_imp,num,factPair,val_mem,val_successor,tm_pair,v1,v2,v3,v4,tm_up,tm_v0]
  have sEq (m : Nat) : ((of_nat m : bSet B) =ᴮ bSet.succ (of_nat i)) = flag (m = i+1) := by
    rw [← check_succ_eq_succ_check,flag_nat]
  simp_rw [sEq]
  rw [inf_pick]
  rfl

def iter (a : Nat) (g : Nat → Nat → Nat) : Nat → Nat :=
  Nat.rec a g

theorem valuation_iter (a n r : Nat) (g : Nat → Nat → Nat) :
    (⨅ s : bSet B, (inGraph s 0 a ⊓ closedValue g s ⇒ᵇ inGraph s n r)) =
      flag (r = iter a g n) := by
  apply le_antisymm
  · refine iInf_le_of_le (functionGraph (iter a g)) ?_
    rw [← inGraph_spec (iter a g) n r]
    apply mpB le_rfl
    refine le_inf (by rw [inGraph_spec]; exact flag_in rfl) ?_
    refine le_iInf fun i => le_iInf fun j => imp_intro fun p _ pn v => ?_
    rw [inGraph_spec] at v ⊢
    rw [flag_out pn v]
    exact flag_in rfl
  · apply le_iInf
    intro s
    apply imp_intro
    intro p l pn h
    rw [flag_out pn l]
    clear l
    induction n with
    | zero => exact h.trans inf_le_left
    | succ n ih =>
      exact mpB (le_iInf_iff.mp (le_iInf_iff.mp (h.trans inf_le_right) n)
        (iter a g n)) ih

theorem iterate_has {v : Env B n} {K F : NCode n} {G : NCode (n+2)}
    {k a : Nat} {g : Nat → Nat → Nat} (hk : Has v K k) (hf : Has v F a)
    (hg : ∀ i j, Has (num (num v i) j) G (g i j)) :
    Has v (iterate K F G) (iter a g k) := by
  intro r
  simp only [iterate,val_all,val_imp,val_and,seed_eq hf,step_eq hg,goal_eq hk]
  exact valuation_iter _ _ _ _

open List.Vector

/-- A derivation tree, kept in Type so that it can generate syntax.
The only choice involved in selecting a translation is choosing
a primitive-recursion derivation of a specified numerical function.
No model or truth predicate is used in that selection. -/
inductive Recipe : {k : Nat} → (List.Vector Nat k → Nat) → Type
| zero : @Recipe 0 fun _ => 0
| succ : @Recipe 1 fun v => v.head.succ
| get {k} (i : Fin k) : Recipe fun v => v.get i
| comp {m k} {f : List.Vector Nat k → Nat} (g : Fin k → List.Vector Nat m → Nat)
    (a : Recipe f) (b : ∀ i, Recipe (g i)) :
    Recipe fun x => f (ofFn fun i => g i x)
| prec {k} {f : List.Vector Nat k → Nat} {g : List.Vector Nat (k+2) → Nat}
    (a : Recipe f) (b : Recipe g) : Recipe fun x : List.Vector Nat (k+1) =>
      Nat.rec (f x.tail) (fun i y => g (i ::ᵥ y ::ᵥ x.tail)) x.head

theorem recipe_exists {k} {f : List.Vector Nat k → Nat} (h : Primrec f) :
    Nonempty (Recipe f) := by
  have hp := Nat.Primrec'.of_prim h
  clear h
  induction hp with
  | zero => exact ⟨.zero⟩
  | succ => exact ⟨.succ⟩
  | get i => exact ⟨.get i⟩
  | comp g _ _ a b => exact ⟨.comp g (Classical.choice a) (fun i => Classical.choice (b i))⟩
  | prec _ _ a b => exact ⟨.prec (Classical.choice a) (Classical.choice b)⟩

def stepArgs {k : Nat} (x : Fin (k+1) → NCode n) : Fin (k+2) → NCode (n+2) :=
  Fin.cases (arg v1) (Fin.cases (arg v0) (fun i => liftN (liftN (x i.succ))))

def Recipe.form {k : Nat} {f : List.Vector Nat k → Nat}
    (a : Recipe f) {d : Nat} (x : Fin k → NCode d) : NCode d :=
  match a with
  | .zero => Sacks.Syntax.zero
  | .succ => next (x 0)
  | .get i => x i
  | .comp _ u v => u.form (fun i => (v i).form x)
  | .prec u v => iterate (x 0) (u.form fun i => x i.succ) (v.form (stepArgs x))

theorem get_shift {k : Nat} (y : List.Vector Nat (k+1)) (i : Fin k) :
    y.tail.get i = y.get i.succ := List.Vector.get_tail y i

theorem Recipe.correct {k : Nat} {f : List.Vector Nat k → Nat} (a : Recipe f)
    {x : Fin k → NCode n} {v : Env B n} {y : List.Vector Nat k}
    (h : ∀ i, Has v (x i) (y.get i)) :
    Has v (a.form x) (f y) := by
  induction a generalizing n with
  | zero => exact zero_has v
  | succ =>
    rw [Recipe.form]
    apply Has.next
    simpa only [get_zero] using h 0
  | get i => exact h i
  | comp g u t hu ht =>
    rw [Recipe.form]
    apply hu
    intro i
    rw [get_ofFn]
    exact ht i h
  | @prec k f g u t hu ht =>
    rw [Recipe.form]
    apply iterate_has (k:=y.head) (a:=f y.tail) (g:=fun i j => g (i ::ᵥ j ::ᵥ y.tail))
    · simpa only [get_zero] using h 0
    · apply hu
      intro i
      exact (get_shift y i).symm ▸ h i.succ
    · intro i j
      apply ht
      intro l
      cases l using Fin.cases with
      | zero =>
        simp only [stepArgs,Fin.cases_zero,get_cons_zero]
        apply arg_has
        simp only [v1,num,tm_v0,tm_up]
      | succ l =>
        cases l using Fin.cases with
        | zero =>
          simp only [stepArgs,Fin.cases_succ,Fin.cases_zero,get_cons_succ,get_cons_zero]
          exact arg_has rfl
        | succ l =>
          simp only [stepArgs,Fin.cases_succ,get_cons_succ]
          exact (get_shift y l).symm ▸ ((h l.succ).weaken i).weaken j

/-- The uniform graph formula of a primitive recursive n-ary operation. -/
def formula {k} {f : List.Vector Nat k → Nat} (h : Primrec f) (x : Fin k → NCode n) :
    NCode n := (Classical.choice (recipe_exists h)).form x

theorem formula_correct {k} {f : List.Vector Nat k → Nat} (h : Primrec f)
    {x : Fin k → NCode n} {v : Env B n} {y : List.Vector Nat k}
    (a : ∀ i, Has v (x i) (y.get i)) :
    Has v (formula h x) (f y) :=
  (Classical.choice (recipe_exists h)).correct a

end Sacks.Syntax
