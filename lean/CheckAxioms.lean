import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Run in an importing file so all project modules are present in the
environment header. This includes private and generated declarations. -/
open Lean Elab Command

elab "#audit_orientation" : command => do
  let env ← getEnv
  let mut count := 0
  let mut mods := 0
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if (`Orientation).isPrefixOf modName then
      mods := mods + 1
      for name in data.constNames.qsort Name.lt do
        let axs ← collectAxioms name
        for ax in axs do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "unexpected axiom {ax} used by {name}"
        IO.println s!"{modName}\t{name}\t{axs}"
        count := count + 1
  if count == 0 then throwError "missing Orientation imports"
  IO.println s!"Checked {count} declarations in {mods} modules."
