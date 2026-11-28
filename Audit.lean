import Density
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let mut targets : Array Name := #[]
  for (n, _) in env.constants do
    if `Density |>.isPrefixOf n then
      targets := targets.push n
  let (_, s) := ((targets.forM CollectAxioms.collect).run env).run {}
  logInfo m!"{targets.size} declarations; axioms: {s.axioms}"
  for a in s.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throwError m!"Unexpected proof dependency {a}"
