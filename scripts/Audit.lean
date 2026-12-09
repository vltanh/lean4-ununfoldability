/-
Axiom audit adapted from scripts/Audit.lean in
https://github.com/vltanh/lean4-regular-polygon-tiling at
674a07565aafe591031db22888cf160e1796d896 (Apache-2.0).
-/
module

public meta import Lean.Elab.Command
import all Palomar.Solution
import all Ununfoldability
import all Ununfoldability.Edge
import all Ununfoldability.Edge.Cells
import all Ununfoldability.Edge.Certificate
import all Ununfoldability.Edge.Combinatorics
import all Ununfoldability.Edge.Cover
import all Ununfoldability.Edge.Data
import all Ununfoldability.Edge.Data.Part00
import all Ununfoldability.Edge.Data.Part01
import all Ununfoldability.Edge.Data.Part02
import all Ununfoldability.Edge.Data.Part03
import all Ununfoldability.Edge.Data.Part04
import all Ununfoldability.Edge.Data.Part05
import all Ununfoldability.Edge.Data.Part06
import all Ununfoldability.Edge.Data.Part07
import all Ununfoldability.Edge.Data.Part08
import all Ununfoldability.Edge.Data.Part09
import all Ununfoldability.Edge.Data.Part10
import all Ununfoldability.Edge.Data.Part11
import all Ununfoldability.Edge.Data.Part12
import all Ununfoldability.Edge.Data.Part13
import all Ununfoldability.Edge.Data.Part14
import all Ununfoldability.Edge.Data.Part15
import all Ununfoldability.Edge.Data.Part16
import all Ununfoldability.Edge.Data.Part17
import all Ununfoldability.Edge.Data.Part18
import all Ununfoldability.Edge.Definitions
import all Ununfoldability.Edge.Development
import all Ununfoldability.Edge.Interval
import all Ununfoldability.Edge.RigidPlacement.Bridge
import all Ununfoldability.Edge.RigidPlacement.Geometry

/-! Check the axioms of every declaration in the library and Solution, including private
declarations. Each module is imported with `import all` to expose its proof bodies. -/

open Lean Elab Command

elab "#audit" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array String := #[]
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`Ununfoldability).isPrefixOf moduleName || moduleName == `Palomar.Solution then
      for decl in moduleData.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          failures := failures.push s!"{decl}: {unexpected.toList}"
  unless failures.isEmpty do
    throwError ("Unexpected axioms:\n" ++ "\n".intercalate failures.toList)
  logInfo "The library and Solution use only Lean's standard axioms."

#audit
