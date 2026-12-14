import Sacks.Formal

/-!
# A version with arbitrary sets as domains

We use the domain X itself and a relation R on X. An injection of X
into the reals expresses the size bound. Each principal ideal must be
covered by a partial function from ω. Graphs are tested only on the
indicated domains and ranges. Extraneous ordered pairs can be discarded.

Bounded quantification over X is evaluated using its name indices,
including their Boolean weights. Different indices may still denote
equal sets. All comparison and uniqueness clauses use set equality.
-/
set_option autoImplicit false
noncomputable section
namespace Sacks.Domain
open Fol bSet Syntax
open scoped Flypitch

variable {B : Type} [NontrivialCompleteBooleanAlgebra B] {n : Nat}

def allIn (t : T n) (f : F (n+1)) : F n := bd_all (bd_imp (mem' v0 (up t)) f)

theorem allIn_val (v : Env B n) (t : T n) (f : F (n+1)) :
    val v (allIn t f) = ⨅ i : (tm v t).type, ((tm v t).bval i ⇒ᵇ
      val (push v ((tm v t).func i)) f) := by
  simp only [allIn,val_all,val_imp,val_mem,tm_v0,tm_up]
  exact (bounded_forall (v:=tm v t) (h_congr:=push_ext v f)).symm

def partialOrderF (X R : T n) : F n :=
  bd_and (allIn X (factPair v0 v0 (up R))) (bd_and
    (allIn X (allIn (up X) (bd_imp
      (bd_and (factPair v1 v0 (up (up R))) (factPair v0 v1 (up (up R)))) (bd_equal v1 v0))))
    (allIn X (allIn (up X) (allIn (up (up X)) (bd_imp
      (bd_and (factPair v2 v1 (up (up (up R)))) (factPair v1 v0 (up (up (up R)))))
      (factPair v2 v0 (up (up (up R)))))))))

def listF (X R x s : T n) : F n :=
  bd_and
    (allIn X (bd_imp (factPair v0 (up x) (up R)) (exN (factPair v0 v1 (up (up s))))))
    (forN (allIn (up X) (allIn (up (up X)) (bd_imp
      (bd_and (factPair v2 v1 (up (up (up s)))) (factPair v2 v0 (up (up (up s)))))
      (bd_equal v1 v0)))))

def localF (X R : T n) : F n :=
  allIn X (bd_ex (listF (up (up X)) (up (up R)) v1 v0))

def totalF (X A : T n) : F n := allIn X (exR (factPair v1 v0 (up (up A))))

def injectiveF (X A : T n) : F n :=
  bd_and (totalF X A)
    (allIn X (allIn (up X) (forR (forR (bd_imp
      (bd_and (factPair v3 v1 (up (up (up (up A))))) (factPair v2 v0 (up (up (up (up A))))))
      (bi (bd_equal v3 v2) (bd_equal v1 v0)))))))

def embeddingF (X R G : T n) : F n :=
  bd_and (totalF X G)
    (allIn X (allIn (up X) (forR (forR (bd_imp
      (bd_and (factPair v3 v1 (up (up (up (up G))))) (factPair v2 v0 (up (up (up (up G))))))
      (bi (factPair v3 v2 (up (up (up (up R))))) (redF v1 v0)))))))

/-- X, R and all three types of graph are variables ranging over sets. -/
def sentence : Fol.sentence L_ZFC :=
  bd_all (bd_all (bd_imp
    (bd_and (partialOrderF v1 v0) (bd_and (localF v1 v0) (bd_ex (injectiveF v2 v0))))
    (bd_ex (embeddingF v2 v1 v0))))

variable (X R : bSet B)

abbrev atX (f : X.type → B) := ⨅ i, (X.bval i ⇒ᵇ f i)
abbrev EqX (i j : X.type) := (X.func i =ᴮ X.func j)
abbrev E (i j : X.type) := (pair (X.func i) (X.func j) ∈ᴮ R)
abbrev Mark (A : bSet B) (i : X.type) (u : RealB B) := (pair (X.func i) (nomega u) ∈ᴮ A)
abbrev Lists (s : bSet B) (k : Nat) (i : X.type) := (pair (of_nat k) (X.func i) ∈ᴮ s)

def order : B :=
  atX X (fun i => E X R i i) ⊓
  (atX X (fun i => atX X (fun j => (E X R i j ⊓ E X R j i ⇒ᵇ EqX X i j))) ⊓
   atX X (fun i => atX X (fun j => atX X (fun k => (E X R i j ⊓ E X R j k ⇒ᵇ E X R i k)))))

def enumerates (i : X.type) (s : bSet B) : B :=
  atX X (fun j => (E X R j i ⇒ᵇ ⨆ k, Lists X s k j)) ⊓
  (⨅ k, atX X (fun j => atX X (fun l => (Lists X s k j ⊓ Lists X s k l ⇒ᵇ EqX X j l))))

def count : B := atX X (fun i => ⨆ s, enumerates X R i s)
def total (A : bSet B) : B := atX X (fun i => ⨆ u, Mark X A i u)
def injection (A : bSet B) : B :=
  total X A ⊓ atX X (fun i => atX X (fun j => ⨅ u, ⨅ v,
    (Mark X A i u ⊓ Mark X A j v ⇒ᵇ (EqX X i j ↔ᵇ (u ≈ᵣ v)))))
def embed (G : bSet B) : B :=
  total X G ⊓ atX X (fun i => atX X (fun j => ⨅ u, ⨅ v,
    (Mark X G i u ⊓ Mark X G j v ⇒ᵇ (E X R i j ↔ᵇ (u ≤ᵀᵇ v)))))

def assertions (B : Type) [NontrivialCompleteBooleanAlgebra B] : B :=
  ⨅ X : bSet B, ⨅ R : bSet B, (order X R ⊓ (count X R ⊓ (⨆ A, injection X A)) ⇒ᵇ ⨆ G, embed X R G)

theorem order_val (v : Env B n) (t r : T n) :
    val v (partialOrderF t r) = order (tm v t) (tm v r) := by
  unfold partialOrderF order atX
  rw [val_and,val_and,allIn_val,allIn_val,allIn_val]
  refine congrArg₂ (· ⊓ ·) ?_ (congrArg₂ (· ⊓ ·) ?_ ?_)
  · simp only [factPair,val_mem,tm_pair,tm_v0,tm_up]
  · apply iInf_congr; intro i
    rw [allIn_val,tm_up]
    simp only [factPair,val_imp,val_and,val_mem,val_eq,tm_pair,v1,tm_v0,tm_up]
  · apply iInf_congr; intro i
    rw [allIn_val,tm_up]
    apply congrArg (implies _)
    apply iInf_congr; intro j
    rw [allIn_val,tm_up,tm_up]
    simp only [factPair,val_imp,val_and,val_mem,tm_pair,v1,v2,tm_v0,tm_up]

theorem count_val (v : Env B n) (t r : T n) :
    val v (localF t r) = count (tm v t) (tm v r) := by
  unfold localF count enumerates atX
  rw [allIn_val]
  apply iInf_congr; intro i; apply congrArg (implies _)
  rw [val_ex]
  apply iSup_congr; intro s
  rw [listF,val_and,allIn_val,tm_up,tm_up,val_forN]
  apply congrArg₂ (· ⊓ ·)
  · simp only [factPair,val_imp,val_mem,val_exN,tm_pair,v1,num,tm_v0,tm_up]
  · apply iInf_congr; intro k
    rw [allIn_val,num,tm_up,tm_up,tm_up]
    apply iInf_congr; intro j
    rw [allIn_val,tm_up,tm_up,tm_up,tm_up]
    simp only [factPair,val_and,val_imp,val_mem,val_eq,tm_pair,v1,v2,tm_v0,tm_up]

theorem total_val (v : Env B n) (t a : T n) :
    val v (totalF t a) = total (tm v t) (tm v a) := by
  simp only [totalF,total,atX,allIn_val,factPair,val_exR,val_mem,tm_pair,v1,real,tm_up,tm_v0]

theorem injection_val (v : Env B n) (t a : T n) :
    val v (injectiveF t a) = injection (tm v t) (tm v a) := by
  unfold injectiveF injection atX
  rw [val_and,total_val,allIn_val]
  apply congrArg (fun y => total (tm v t) (tm v a) ⊓ y)
  apply iInf_congr; intro i
  rw [allIn_val,tm_up]
  simp only [factPair,val_forR,val_and,val_imp,val_bi,val_eq,val_mem,tm_pair,v1,v2,v3,
    real,tm_up,tm_v0,real_eq]

theorem embed_val (v : Env B n) (t r a : T n) :
    val v (embeddingF t r a) = embed (tm v t) (tm v r) (tm v a) := by
  unfold embeddingF embed atX
  rw [val_and,total_val,allIn_val]
  apply congrArg (fun y => total (tm v t) (tm v a) ⊓ y)
  apply iInf_congr; intro i; apply congrArg (implies _)
  rw [allIn_val,tm_up]
  apply iInf_congr; intro j; apply congrArg (implies _)
  simp only [val_forR,val_and,val_imp,val_bi]
  apply iInf_congr; intro x
  apply iInf_congr; intro y
  rw [redF_val (a:=x) (b:=y) (by simp only [v1,real,tm_up,tm_v0]) (by rfl)]
  simp only [factPair,val_mem,tm_pair,v1,v2,v3,real,tm_up,tm_v0]

theorem value (B : Type) [NontrivialCompleteBooleanAlgebra B] :
    ⟦sentence⟧[V B] = assertions B := by
  change val (B:=B) DVec.nil sentence = _
  simp only [sentence,assertions,val_all,val_imp,val_and,order_val,count_val,val_ex,
    injection_val,embed_val,v1,v2,tm_v0,tm_up]

end Sacks.Domain
