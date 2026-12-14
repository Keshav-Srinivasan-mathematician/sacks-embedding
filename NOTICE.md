# Source notice

## Flypitch4

The 16 files in `Flypitch4/` come from the [Lean 4 port of Flypitch](https://github.com/ianklatzco/flypitch/tree/ad649f89e9f3107b7e2ea97a58b2eafdfc80b815/flypitch4/Flypitch4) at commit `ad649f89e9f3107b7e2ea97a58b2eafdfc80b815`. They retain the original notices and are included under the [Apache License 2.0](LICENSE-Flypitch). The included files are the transitive imports used here. They are unmodified copies of the source checkout.

The Flypitch project developed formal first-order logic, Boolean-valued semantics and independence proofs. See Han and van Doorn, [A Formal Proof of the Independence of the Continuum Hypothesis](https://florisvandoorn.com/papers/flypitch-cpp-2020.pdf). The Sacks results in this archive are separate work.

## Build dependencies

[Lean](https://github.com/leanprover/lean4/tree/3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc) is selected by `lean-toolchain`. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/83a5988a25fdd78621774a57af7e1f5c55f24289) is selected by `lakefile.toml`. The exact transitive dependency revisions appear in `lake-manifest.json`. Lake supplies these external dependencies.

## Project files

The files under `Sacks/`, the root module `Sacks.lean`, the verification code and the guide develop the embedding argument. The formalization continues an earlier partial Lean development and a proposed manuscript on the side-by-side Sacks model. The proof guide describes changes in formulation and method.
