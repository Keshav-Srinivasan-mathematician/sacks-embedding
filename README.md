# Sacks’s embedding conjecture in Lean 4

The main result is [`Sacks.sacks_embedding`](Sacks.lean). It has no hypotheses. For one closed sentence φ in the language of membership and equality, Lean proves all of the following.

* In the two-valued universe, φ holds exactly when every partial order of cardinality at most the continuum with countable principal lower sets admits an order embedding into the Turing degrees. This is [Sacks’s embedding question](https://www.openlogicproblems.com/problems/21).
* There is no formal proof of φ from ZFC and no formal proof of ¬φ from ZFC.
* Neither ZFC + φ nor ZFC + ¬φ has a formal proof of falsity.

The first item is an equivalence that identifies the sentence. The next two concern derivations in first-order classical logic. Lean is the external metatheory throughout. No assumption of CH, consistency, a generic filter, a set-theoretic model, or a coding lemma is an input to the main theorem.

## Verify the archive

Extract it in a fresh folder. From the directory with `lakefile.toml` and `lean-toolchain`, run the following with Python 3.8+, Git and the [elan Lean toolchain manager](https://github.com/leanprover/elan).

```sh
python verify.py --cache
```

Use `python3` where appropriate. This checks SHA-256 hashes, asks Lake for the pinned compiler, fetches the Mathlib build cache for the imports, builds the project, checks Git revisions, runs [the audit](Audit.lean) and replays the compiled proof with Lean’s kernel. The first run needs network access for dependencies. Omit `--cache` to skip the cache request. The standard commands also work without Python.

```sh
lake build
lake env lean Audit.lean
lake env leanchecker --fresh -v Sacks
```

The final command can be quiet for several minutes. Success means exit status 0. `--fresh` replays all constants of the root module and its imports into an empty environment. It uses Lean’s own kernel. Some bundled Flypitch4 files emit linter and deprecation warnings.

The audit checks the four conclusions separately and rejects any axiom dependency beyond `propext`, `Classical.choice`, and `Quot.sound`. It also visits every declaration in the imported Sacks and Flypitch4 modules. This includes generated declarations. Commented examples in the upstream Flypitch4 code are inactive. The archive contains source and build metadata only. `SHA256SUMS` covers all other files in the archive.

As an additional check, [DependencyAudit.lean](DependencyAudit.lean) traverses the types and bodies of constants reachable from the main theorem. It examines the kernel environment directly and bypasses stored axiom summaries. Run this separately after the build.

```sh
lake env lean DependencyAudit.lean
```

## What to inspect

Open [the theorem file](Sacks.lean) and [the proof guide](PROOF.md) first. The following declarations are useful for an independent review.

| Question | Lean declaration |
| --- | --- |
| Which first-order axioms are used? | [`Sacks.Pure.ZFC`](Sacks/ZFCAxioms.lean) |
| What is the exact sentence before removing function symbols? | [`Sacks.Domain.sentence`](Sacks/Domain.lean) |
| How are those symbols removed? | [`Sacks.Pure.translate_value`](Sacks/Eliminate.lean) |
| Which sentence receives both proofs? | [`Sacks.Pure.conjecture`](Sacks/Pure.lean) |
| What does it mean using subsets of ℕ? | [`Sacks.Pure.sets`](Sacks.lean) |
| Why does the internal computation relation agree with Mathlib? | [`Sacks.TR_iff_turingReducible`](Sacks/Transcript.lean) |
| Where are both Boolean truth values established? | [`Sacks.Pure.positive` and `Sacks.Pure.negative`](Sacks/Pure.lean) |
| What proves nonderivability and consistency? | [`Sacks.Pure.independence` and `Sacks.Pure.consistency`](Sacks/Pure.lean) |

In particular, `Sacks.Pure.sets` identifies φ with the following ordinary assertion, where `oracle A` is the total characteristic function of the set A with values 0 and 1.

```lean
∀ (P : Type) [PartialOrder P], #P ≤ 2 ^ ℵ₀ → (∀ x : P, (Set.Iic x).Countable) →
  ∃ f : P → Set ℕ, ∀ x y, x ≤ y ↔ TuringReducible (oracle (f x)) (oracle (f y))
```

The biconditional requires preservation and reflection. Antisymmetry makes the induced degree map injective. The equivalent formulation with Mathlib’s `OrderEmbedding` uses the range of total binary oracles inside `TuringDegree`, since the latter also admits degrees of partial functions. `Sacks.Pure.exact_size` checks the formulation with size equal to the continuum, as used by [Higuchi and Lutz](https://arxiv.org/abs/2309.01876).

## Additional results

* [`Sacks.aleph_one` and `Sacks.of_CH`](Sacks.lean) give the ordinary positive theorem up to ℵ₁ and its consequence under CH.
* [`Sacks.Pure.counterexample_independence`](Sacks/HeightSentence.lean) treats the existence of a locally countable order of size continuum and height exactly three with no embedding. [`counterexample_interpretation`](Sacks/Characterization.lean) identifies its two-valued meaning.
* [`Sacks.Matching.thirteen_sets`](Sacks/TraceFamily.lean) gives the product-model finite-join theorem for countable subsets. [`Sacks.Codes.size_of_CH`](Sacks/ReadingCodes.lean) checks the ℵ₂ calculation under ground-model CH. These two results use Boolean-valued names directly.
* [`Sacks.flypitch`](Sacks.lean) gives the conclusion separately for Flypitch’s own extended ZFC presentation.

## Scope and provenance

This machine-checked formalization is ready for independent review. In particular, the identification of a mathematical problem with its formal definitions deserves human scrutiny. The external proofs of consistency do not assert that ZFC proves its own consistency. The project does not establish publication priority.

The compiler is Lean 4.30.0-rc2. Mathlib and its dependencies are pinned in [the Lake manifest](lake-manifest.json). The package includes the required Flypitch4 source files and license. See [the source notice](NOTICE.md).
