# Reading the formal proof

The central argument fits into three steps. First, identify a closed sentence φ with Sacks’s question. Next, construct two Boolean-valued set universes in which φ has opposite truth values. Finally, apply soundness for formal proofs to both universes. This guide traces the declarations that carry out each step. The proof itself is in the Lean files.

## 1. Read the endpoints

Start in [Sacks.lean](Sacks.lean). The main theorem has three conjuncts. Write `T` for `Sacks.Pure.ZFC` and `φ` for `Sacks.Pure.conjecture`.

| Part | Meaning |
| --- | --- |
| `Pure.interpretation` | Truth of φ in the two-valued set universe is equivalent to the stated order-embedding property. |
| `Pure.independence` | Both `T ⊢ φ` and `T ⊢ ¬φ` are impossible. |
| `Pure.consistency` | Both `T ∪ {φ}` and `T ∪ {¬φ}` are syntactically consistent. |

In [Flypitch4/Fol.lean](Flypitch4/Fol.lean), `Fol.prf` is an inductive family of classical first-order derivations with equality. `SentTheory.sprovable` says a derivation exists. `SentTheory.is_consistent` excludes derivations of falsity. [Flypitch4/Bfol.lean](Flypitch4/Bfol.lean) proves the Boolean-valued soundness consequences used below.

The proof is a statement in Lean about those formal objects. It uses the resources of Lean’s type theory, including its universe hierarchy. No result here asserts that ZFC proves a consistency statement about itself. The two-valued interpretation theorem also does not decide φ in the ambient Lean universe.

## 2. Inspect the language, axioms and sentence

[Membership.lean](Sacks/Membership.lean) defines a language with an empty family of function symbols and just one binary relation symbol. Equality belongs to the logic. The model `Pure.U B` interprets membership and equality on Boolean-valued sets. Quantifiers range over all names. Here “bounded formula” refers to the number of available free variables. Quantifiers can range over the entire universe.

[ZFCAxioms.lean](Sacks/ZFCAxioms.lean) specifies the theory as a set of sentences. The axiom proofs are independent of the embedding construction.

* [BasicAxioms.lean](Sacks/BasicAxioms.lean) gives extensionality, empty set, unordered pairing, union, power set, infinity and foundation.
* [Schemas.lean](Sacks/Schemas.lean) gives separation and functional replacement for every formula with any finite number of parameters. The range in replacement is exact.
* [Selectors.lean](Sacks/Selectors.lean) gives choice as the existence of a choice function on each family of nonempty sets. The first-occurrence construction respects Boolean equality even when different indices can denote the same set on part of a condition.

The closed formula is easiest to read before the elimination of definable operations. [Domain.lean](Sacks/Domain.lean) universally quantifies a set X and a relation R. All clauses for R concern pairs from X. Its antecedent requires a partial order, an injection of X into ℘(ω), and, for each x, a partial function from ω into X whose range covers every y with y R x. This handles empty domains and finite ideals.

The conclusion asks for a graph G assigning at least one subset of ω to each point. For **every** pair of assigned representatives u at x and v at y the equivalence is

```text
x R y  ↔  u ≤T v.
```

Reflexivity makes all representatives at a point Turing equivalent. Antisymmetry ensures distinct points have distinct degrees. There is no requirement to preserve joins.

[SetGraphs.lean](Sacks/SetGraphs.lean) specifies the empty set, Kuratowski pairs, power set, union and the least inductive set by membership formulas. [Eliminate.lean](Sacks/Eliminate.lean) recursively replaces terms by variables constrained by those graphs. `Pure.translate_value` proves the transformation preserves the Boolean value of **every** closed input formula in these universes. [Pure.lean](Sacks/Pure.lean) applies it to the one sentence above. The pure ZFC result uses `Pure.models` directly. The separate `Sacks.flypitch` theorem uses the extended theory from [Flypitch4/Zfc.lean](Flypitch4/Zfc.lean).

## 3. Check computability and the coding of orders

A finite oracle computation is represented by a program index, input, proposed output bit, finite prefix and a certificate for a bounded computation. [Programs.lean](Sacks/Programs.lean) uses Mathlib’s partial-recursive evaluator. For each input and **both** output bits the existence of an accepting certificate must agree with the bit of the answer real. Requiring both implications excludes spurious outputs.

* [Oracle.lean](Sacks/Oracle.lean) turns such a reduction into Mathlib oracle recursion by searching through certificates.
* [Transcript.lean](Sacks/Transcript.lean) proves the converse by induction on relative recursion. Successful computations have finite support and persist on longer correct prefixes. The conclusion is `Sacks.TR_iff_turingReducible`.
* [Arith.lean](Sacks/Arith.lean) and [MachineFormula.lean](Sacks/MachineFormula.lean) build first-order graphs for the primitive-recursive tests. The primitive recursion step uses closure under the step rule and an attaining graph. `Recipe.correct` works for every recipe representing the specified operation. The construction uses classical choice to select recipes from their proved existence. The resulting closed syntax need not be executable with `#eval`.
* [Boolean.lean](Sacks/Boolean.lean) gives the Boolean version of the computation relation. [Formal.lean](Sacks/Formal.lean) proves that the coded sentence on all binary sequences has precisely the Boolean value used by the two model constructions. Here reals are binary sequences, equivalently subsets of ℕ.

[Padding.lean](Sacks/Padding.lean), [Pullback.lean](Sacks/Pullback.lean) and [Equivalent.lean](Sacks/Equivalent.lean) pass between arbitrary X and the entire set of reals. The unused reals can be made isolated. The two formulas have the same truth value for every full Boolean-valued set universe used in the proof. [Interpretation.lean](Sacks/Interpretation.lean) and [Characterization.lean](Sacks/Characterization.lean) identify the two-valued meaning with ordinary partial orders, Mathlib order embeddings and, separately, characteristic functions of subsets of ℕ.

## 4. Build the positive model

The key invariant in [Extension.lean](Sacks/Extension.lean) is `Diagram.Good`. Ordered pairs receive reductions. In addition, if a test on a finite tuple has no witness, one can change a designated real while maintaining that failure, preserving prescribed prefixes and fixing points outside its upper cone. If an unintended reduction existed, changing its answer real while fixing the oracle would contradict this flexibility. This is `Good.compare`.

[Diagram.lean](Sacks/Diagram.lean) and `Diagram.extend` implement the countable extension step by finite constraints on columns. The right-hand bit of each copy equation has smaller index. [Schedule.lean](Sacks/Schedule.lean) proves finite character at unions and coherence of the recursion. Applying it to a chain of countable downward closures gives [the ordinary theorem up to ℵ₁](Sacks/AlephOne.lean).

For the independence proof, [Collapse.lean](Sacks/Collapse.lean) uses countable initial sequences of reals ordered by end extension. Countable closure lets one decide real names by strengthening a condition. Downward closed parts of a named order become settled along the tree of conditions. [Positive.lean](Sacks/Positive.lean) combines their coherent embeddings and proves `Sacks.Collapse.yes`. Thus the positive construction works without assuming CH or using a separate formal derivation of the embedding theorem inside ZFC.

## 5. Build the negative model

[Obstruction.lean](Sacks/Obstruction.lean) defines a relation on **all** binary reals. Two initial bits distinguish bottom, middle, top and isolated points. A middle point lists its bottom predecessors in columns. A top point uses its first thirteen columns to name middle predecessors and also lies above their lower cones. [Height.lean](Sacks/Height.lean) exhibits a three-element strict chain and excludes four-element chains, even locally below nonzero conditions.

The product uses countable support and perfect subsets of Cantor space, with the regular-open completion as Boolean algebra. See [Trees](Sacks/Trees.lean), [Product](Sacks/Product.lean), [Splice](Sacks/Splice.lean) and [Reading](Sacks/Reading.lean). Fusion gives continuous readings of names, including sequences of choices from Boolean joins. [Delta.lean](Sacks/Delta.lean) proves the required Δ-system argument above the ground continuum.

Suppose an embedding exists on a nonzero condition. Take bottom images xᵢ of the coordinate reals and images bₛ of middle points for lists s. Order reflection gives an exact trace. A bottom image xᵢ is reducible to bₛ precisely where the i-th coordinate occurs in s. A chosen isolated point has an image z. For any thirteen middle images, a top image is an upper bound of them which does not compute z. These two properties are separated in the code as `Pattern` and `Pattern.Avoids`.

### One middle real and a ground real

[Independent.lean](Sacks/Independent.lean) formalizes what it means for a name to omit a coordinate. [Blocks.lean](Sacks/Blocks.lean) uses exact traces to build one list whose middle image cannot locally omit any coordinate in a countable reading of the target. [Recover.lean](Sacks/Recover.lean) uses perfect-set refinement to recover each target bit from a sufficiently long prefix of that image. The finite decisions are recorded by a ground real. [Joint.lean](Sacks/Joint.lean) supplies an actual procedure that uses that table and the middle image.

### Twelve more middle reals

[Match.lean](Sacks/Match.lean) and [Groups.lean](Sacks/Groups.lean) thin twice. The first thinning aligns bottom readings on a common root. The second comes after choosing groups, their middle names and their lists of reduction indices. [FrameMap.lean](Sacks/FrameMap.lean) organizes twelve groups into six pairs. Corresponding private coordinates can first be identified and then varied separately.

[Witness.lean](Sacks/Witness.lean) distinguishes soundness at every point where a finite run converges from the dense availability of a convergent run. It does not assume totality on an identified diagonal. [Core.lean](Sacks/Core.lean) cycles through three groups of two pairs. It arranges which pair shows the first eligible new disagreement. The decoder searches bounded sets of program pairs, using two initial integers and the previously observed times. It does not need the infinite witness list of reduction indices.

[Negative.lean](Sacks/Negative.lean) pulls the perfect product back to a forcing condition and proves that the resulting procedure computes the requested ground real. Combining these twelve images with the first one gives thirteen.

### The contradiction

[`Pattern.combine_thirteen`](Sacks/Thirteen.lean) proves the stronger statement needed for the order argument. **Every** common upper bound of the thirteen images computes the target. [`Matching.finite_cover`](Sacks/Negative.lean) proves this from the trace pattern alone. Apply it to z. The top image for the resulting tuple both computes z and must avoid z. This contradiction gives `Matching.no`.

[TraceFamily.lean](Sacks/TraceFamily.lean) separately gives the least-upper-bound property of the interleaved join and the countable-subset version of the thirteen-way theorem. A subset has a Boolean membership value per label. Countability is witnessed by a sequence of partial label names. The tuple may vary below different conditions.

## 6. Compare with the manuscript and conclude

The product index set has size the successor of the ground continuum. Under ground-model CH this is ℵ₂. [Preservation.lean](Sacks/Preservation.lean) rules out Boolean-valued surjections from smaller ground sets to larger ones under that hypothesis. [ReadingCodes.lean](Sacks/ReadingCodes.lean) gives a list of real names indexed by the coordinates and proves that no shorter ground-indexed list suffices on any nonzero condition. These are direct calculations with Boolean-valued names. The main independence proof needs no cardinal-preservation assumption.

The earlier manuscript uses sets of labels as the actual points. The formal obstruction uses lists, permits repeated labels, and allows extra isolated points. It gives every tuple of thirteen middle points a common top bound. These choices simplify the first-order domain and keep the size equal to the continuum. The sharper height-three statement is verified separately in [HeightSentence.lean](Sacks/HeightSentence.lean).

Finally, [Pure.lean](Sacks/Pure.lean) proves that the collapse universe forces φ and the product universe forces ¬φ. Both satisfy the same pure ZFC axioms. A derivation of either disputed sentence would have to be true in the universe forcing its negation. Nontriviality of each Boolean algebra rules that out. The consistency proofs apply the same soundness argument to the two extended theories.
