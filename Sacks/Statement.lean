import Sacks.Boolean

/-!
The higher-order reading of our first-order sentence.

* We quantify over orders on all subsets of omega. This is the usual
  padding presentation: add isolated points to the image of any injection
  into Cantor space. Sequences of subsets are coded by pairing on omega.
* A graph may have more than one representative at one element. The
  order equivalence makes these representatives Turing equivalent.
* Binary relations must respect equality on every Boolean restriction.
  We derive, rather than assume, the selection of actual names for images.
-/

set_option autoImplicit false
namespace Sacks

variable {B : Type} [CompleteBooleanAlgebra B] {p q : B}

def row (x : RealB B) (i : Nat) : RealB B := fun n => x (Nat.pair i n)
def pack (f : Nat → RealB B) : RealB B := fun i => f i.unpair.1 i.unpair.2

omit [CompleteBooleanAlgebra B] in
@[simp] theorem row_pack (f : Nat → RealB B) (i : Nat) : row (pack f) i = f i := by
  funext k; simp [row, pack]

theorem row_same {x y : RealB B} (h : p ≤ (x ≈ᵣ y)) (i : Nat) :
    p ≤ (row x i ≈ᵣ row y i) :=
  same_iff.mpr fun n => same_iff.mp h (Nat.pair i n)

/-- A binary predicate on reals in the Boolean universe. -/
structure RelB (B : Type) [CompleteBooleanAlgebra B] where
  val : RealB B → RealB B → B
  move : ∀ {p : B} {x y u v : RealB B}, p ≤ (x ≈ᵣ u) → p ≤ (y ≈ᵣ v) →
    p ≤ val x y → p ≤ val u v

instance : CoeFun (RelB B) (fun _ => RealB B → RealB B → B) := ⟨RelB.val⟩

def isOrder (R : RelB B) : B :=
  (⨅ x, R x x) ⊓
  (⨅ x, ⨅ y, (R x y ⊓ R y x ⇒ᵇ (x ≈ᵣ y))) ⊓
  (⨅ x, ⨅ y, ⨅ z, (R x y ⊓ R y z ⇒ᵇ R x z))

def covers (R : RelB B) (x s : RealB B) : B :=
  ⨅ y, (R y x ⇒ᵇ ⨆ i, (y ≈ᵣ row s i))

def locallyCountable (R : RelB B) : B :=
  ⨅ x, ⨆ s, covers R x s

def hypothesis (R : RelB B) : B := isOrder R ⊓ locallyCountable R

def realizes (R G : RelB B) : B :=
  (⨅ x, ⨆ y, G x y) ⊓
    (⨅ x, ⨅ y, ⨅ u, ⨅ v, (G x u ⊓ G y v ⇒ᵇ (R x y ↔ᵇ (u ≤ᵀᵇ v))))

def statement (B : Type) [CompleteBooleanAlgebra B] : B :=
  ⨅ R : RelB B, (hypothesis R ⇒ᵇ ⨆ G, realizes R G)

variable {R G : RelB B} {x y z : RealB B}

theorem order_refl (h : p ≤ hypothesis R) (x : RealB B) : p ≤ R x x :=
  le_iInf_iff.mp (((h.trans inf_le_left).trans inf_le_left).trans inf_le_left) x

theorem order_anti (h : p ≤ hypothesis R) (a : p ≤ R x y) (b : p ≤ R y x) :
    p ≤ (x ≈ᵣ y) :=
  mpB (le_iInf_iff.mp (le_iInf_iff.mp (((h.trans inf_le_left).trans inf_le_left).trans
    inf_le_right) x) y) (le_inf a b)

theorem order_trans (h : p ≤ hypothesis R) (a : p ≤ R x y) (b : p ≤ R y z) :
    p ≤ R x z :=
  mpB (le_iInf_iff.mp (le_iInf_iff.mp (le_iInf_iff.mp
    ((h.trans inf_le_left).trans inf_le_right) x) y) z) (le_inf a b)

theorem order_countable (h : p ≤ hypothesis R) (x : RealB B) :
    p ≤ ⨆ s, covers R x s := le_iInf_iff.mp (h.trans inf_le_right) x

theorem covered {s : RealB B} (h : p ≤ covers R x s) (hy : p ≤ R y x) :
    p ≤ ⨆ i, (y ≈ᵣ row s i) := mpB (le_iInf_iff.mp h y) hy

theorem select_real (V : RealB B → B)
    (ext : ∀ {a b q}, q ≤ (a ≈ᵣ b) → q ≤ V a → q ≤ V b)
    (h : p ≤ ⨆ x, V x) : ∃ x, p ≤ V x := by
  obtain ⟨A,d,hA,hp⟩ := antichain (p:=p) (fun q => ∃ x, q ≤ V x) (by
    intro q l qn
    obtain ⟨x,r,k,rn,g⟩ := pickB qn (l.trans h)
    exact ⟨r,k,rn,x,g⟩)
  choose f hf using (fun a : A => (hA a.val a.property).2.2)
  refine ⟨glue Subtype.val f,hp.trans (iSup_le fun a => ?_)⟩
  exact ext (same_symm (mix_agrees d f a)) (hf a)

structure Embedding (p : B) (R : RelB B) where
  f : RealB B → RealB B
  law : ∀ x y, p ≤ (R x y ↔ᵇ (f x ≤ᵀᵇ f y))

theorem select_embedding (h : p ≤ realizes R G) : Nonempty (Embedding p R) := by
  have chooseY (x : RealB B) : ∃ y, p ≤ G x y :=
    select_real (G x) (fun v h => G.move (same_refl _) v h)
      (le_iInf_iff.mp (h.trans inf_le_left) x)
  choose f hf using chooseY
  refine ⟨f,fun x y => ?_⟩
  have g := h.trans inf_le_right
  simp only [le_iInf_iff] at g
  exact mpB (g x y (f x) (f y)) (le_inf (hf _) (hf _))

namespace Embedding
variable (F : Embedding p R)

def graph : RelB B where
  val x y := ⨆ a, (x ≈ᵣ a) ⊓ (y ≈ᵣ F.f a)
  move := by
    intro b x y u v hx hy h
    apply force_dense
    intro c l cn
    obtain ⟨a,r,t,rn,g⟩ := pickB cn (l.trans h)
    exact ⟨r,t,rn,le_iSup_of_le a (le_inf
      (same_trans ((t.trans l).trans (same_symm hx)) (g.trans inf_le_left))
      (same_trans ((t.trans l).trans (same_symm hy)) (g.trans inf_le_right)))⟩

theorem compare {q : B} (l : q ≤ p) (x y) :
    q ≤ R x y ↔ q ≤ (F.f x ≤ᵀᵇ F.f y) := iff_iff.mp (F.law x y) q l

include F in
theorem restrict {q : B} (l : q ≤ p) : Nonempty (Embedding q R) :=
  ⟨F.f,fun x y => l.trans (F.law x y)⟩

theorem graph_ok : p ≤ realizes R F.graph := by
  refine le_inf (le_iInf fun x => le_iSup_of_le (F.f x) (le_iSup_of_le x
    (le_inf (same_refl _) (same_refl _)))) ?_
  refine le_iInf fun x => le_iInf fun y => le_iInf fun u => le_iInf fun v =>
    imp_intro fun q l _ h => ?_
  apply force_dense
  intro r a rn
  obtain ⟨x',s,b,sn,hx⟩ := pickB rn (a.trans (h.trans inf_le_left) :
    r ≤ ⨆ z, (x ≈ᵣ z) ⊓ (u ≈ᵣ F.f z))
  obtain ⟨y',t,c,tn,hy⟩ := pickB sn ((b.trans a).trans (h.trans inf_le_right) :
    s ≤ ⨆ z, (y ≈ᵣ z) ⊓ (v ≈ᵣ F.f z))
  refine ⟨t,c.trans b,tn,iff_iff.mpr ?_⟩
  intro d e
  have e1 := (e.trans c).trans (hx.trans inf_le_left)
  have e2 := e.trans (hy.trans inf_le_left)
  have e3 := (e.trans c).trans (hx.trans inf_le_right)
  have e4 := e.trans (hy.trans inf_le_right)
  have w := F.compare ((((e.trans c).trans b).trans a).trans l) x' y'
  exact ⟨fun g => red_move (w.mp (R.move e1 e2 g)) (same_symm e3) (same_symm e4),
    fun g => R.move (same_symm e1) (same_symm e2) (w.mpr (red_move g e3 e4))⟩

end Embedding

theorem statement_of (h : ∀ (R : RelB B) (q : B), q ≠ ⊥ → q ≤ hypothesis R →
    ∃ r ≤ q, r ≠ ⊥ ∧ Nonempty (Embedding r R)) :
    ⊤ ≤ statement B := by
  refine le_iInf fun R => imp_intro fun q _ _ g => ?_
  apply force_dense
  intro s l sn
  obtain ⟨r,k,rn,⟨F⟩⟩ := h R _ sn (l.trans g)
  exact ⟨_,k,rn,le_iSup_of_le F.graph F.graph_ok⟩

theorem refute_of (R : RelB B) (h : ⊤ ≤ hypothesis R)
    (no : ∀ p : B, p ≠ ⊥ → Embedding p R → False) :
    ⊤ ≤ (statement B)ᶜ := by
  apply notB_intro
  intro p _ pn g
  have a := mpB (le_iInf_iff.mp g R) (le_top.trans h)
  obtain ⟨G,q,_,qn,hq⟩ := pickB pn a
  exact no q qn (Classical.choice (select_embedding hq))

end Sacks
