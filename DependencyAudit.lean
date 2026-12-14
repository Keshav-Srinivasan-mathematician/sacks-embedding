import Sacks
import Lean.Util.FoldConsts

/-!
An extra check on the main theorem. Walk the actual constant bodies in
the kernel environment, without consulting the stored axiom summaries of
any imported module. This file is a diagnostic and is not imported by Sacks.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut todo := #[``Sacks.sacks_embedding]
  let mut found : Array Name := #[]
  let mut theorems := 0
  let mut count := 0
  repeat
    let some name := todo.back? | break
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some ci := env.find? name | throwError "Missing kernel constant {name}"
    count := count + 1
    if ci.isTheorem then theorems := theorems + 1
    if ci.isAxiom then
      unless allowed.contains name do throwError "Unexpected axiom {name}"
      found := found.push name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then todo := todo.push dep
  unless allowed.all found.contains do
    throwError "Incomplete dependency walk, found {found}"
  logInfo m!"Direct traversal from Sacks.sacks_embedding reached {count} constants, including {theorems} theorems."
  logInfo m!"Kernel axiom declarations reached: {found.qsort Name.lt}"

