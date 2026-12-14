import Sacks
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` after building the package. -/
open Fol bSet
open scoped Flypitch

#print Sacks.Pure.L
#print Sacks.Pure.ZFC
#print Sacks.Pure.conjecture
#print Sacks.Domain.sentence
#print Sacks.question
#print Sacks.Degrees
#print Sacks.oracle
#print Sacks.hasHeightThree
#print Sacks.hasCounterexample
#check Sacks.Pure.sets
#check Sacks.Pure.exact_size
#check Sacks.Pure.counterexample_interpretation
#check Sacks.TR_iff_turingReducible
#check Sacks.Domain.equivalent
#check Sacks.Matching.finite_cover
#check Sacks.Matching.finite_join
#check Sacks.join13_le
#check Sacks.Matching.thirteen_sets
#check Sacks.index_size
#check Sacks.index_size_of_CH
#check Sacks.Codes.size_of_CH
#check Sacks.Matching.no
#check Sacks.Collapse.yes
#check Sacks.Pure.models
#check Sacks.Pure.translate_value
#check Sacks.Pure.positive
#check Sacks.Pure.negative
#check Sacks.aleph_one
#check Sacks.of_CH
#check Sacks.Obstruction.height
#check Sacks.Pure.counterexample_independence
#check Sacks.Pure.counterexample_consistency
#check Sacks.flypitch
#check Sacks.sacks_embedding

-- Verify theorem shapes directly, independently of the conjunction's projections.
example : ¬ (Sacks.Pure.ZFC ⊢ₛ' Sacks.Pure.conjecture) := Sacks.Pure.independence.1
example : ¬ (Sacks.Pure.ZFC ⊢ₛ' (bd_not Sacks.Pure.conjecture : sentence Sacks.Pure.L)) :=
  Sacks.Pure.independence.2
example : SentTheory.is_consistent (insert Sacks.Pure.conjecture Sacks.Pure.ZFC) :=
  Sacks.Pure.consistency.1
example : SentTheory.is_consistent
    (insert (bd_not Sacks.Pure.conjecture : sentence Sacks.Pure.L) Sacks.Pure.ZFC) :=
  Sacks.Pure.consistency.2

example : ¬ (ZFC ⊢ₛ' Sacks.Domain.sentence) := Sacks.Domain.independence.1
example : ¬ (ZFC ⊢ₛ' (bd_not Sacks.Domain.sentence : sentence L_ZFC)) :=
  Sacks.Domain.independence.2
example : SentTheory.is_consistent (insert Sacks.Domain.sentence ZFC) :=
  Sacks.Domain.consistency.1
example : SentTheory.is_consistent (insert (bd_not Sacks.Domain.sentence : sentence L_ZFC) ZFC) :=
  Sacks.Domain.consistency.2

#print axioms Sacks.sacks_embedding
#print axioms Sacks.Pure.independence
#print axioms Sacks.Pure.consistency
#print axioms Sacks.Pure.interpretation
#print axioms Sacks.Pure.sets
#print axioms Sacks.Pure.exact_size
#print axioms Sacks.Pure.counterexample_interpretation
#print axioms Sacks.Pure.models
#print axioms Sacks.of_CH
#print axioms Sacks.Codes.size_of_CH
#print axioms Sacks.Pure.counterexample_independence
#print axioms Sacks.Pure.counterexample_consistency
#print axioms Sacks.flypitch
#print axioms Sacks.Domain.independence
#print axioms Sacks.Domain.consistency
#print axioms Sacks.Domain.interpretation
#print axioms Sacks.Matching.finite_join
#print axioms Sacks.Matching.thirteen_sets
#print axioms Sacks.independence
#print axioms Sacks.consistency

-- Fail on any other dependency, including admitted proofs or native evaluation.
open Lean in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Sacks.sacks_embedding, ``Sacks.flypitch,
                ``Sacks.Pure.L, ``Sacks.Pure.ZFC, ``Sacks.Pure.conjecture,
                ``Sacks.Pure.models, ``Sacks.Pure.translate_value, ``Sacks.Pure.sets,
                ``Sacks.Pure.exact_size, ``Sacks.Pure.counterexample_interpretation,
                ``Sacks.Pure.independence, ``Sacks.Pure.consistency,
                ``Sacks.Pure.interpretation, ``Sacks.Pure.positive, ``Sacks.Pure.negative,
                ``Sacks.aleph_one, ``Sacks.of_CH, ``Sacks.Codes.size_of_CH, ``Sacks.Pure.counterexample_independence,
                ``Sacks.Pure.counterexample_consistency, ``Sacks.Domain.sentence,
                ``Sacks.Domain.equivalent, ``Sacks.Domain.independence,
                ``Sacks.Domain.consistency, ``Sacks.Domain.interpretation,
                ``Sacks.TR_iff_turingReducible, ``Sacks.independence,
                ``Sacks.Matching.thirteen_sets, ``Sacks.join13_le, ``Sacks.index_size_of_CH,
                ``Sacks.consistency, ``Sacks.Matching.finite_cover, ``Sacks.Matching.finite_join,
                ``Sacks.Collapse.yes, ``Sacks.Matching.no] do
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
  logInfo "Axiom audit passed."

-- Check the full set of project and bundled Flypitch4 declarations, including helper lemmas.
open Lean in
run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut modules := 0
  let mut checked := 0
  let mut proofCount := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Sacks).isPrefixOf mod || (`Flypitch4).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        if ci.isAxiom then throwError "Local axiom {ci.name} in {mod}"
        checked := checked + 1
        if ci.isTheorem then proofCount := proofCount + 1
        for ax in ← Lean.collectAxioms ci.name do
          unless allowed.contains ax do
            throwError "Unexpected axiom {ax} in {ci.name} from {mod}"
  unless modules > 0 && proofCount > 0 do
    throwError "No project modules or theorems found"
  logInfo m!"Inspected {checked} declarations including {proofCount} theorems across {modules} project and Flypitch4 modules."
