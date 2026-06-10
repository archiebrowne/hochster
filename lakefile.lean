import Lake

open Lake DSL

package hochster where

require "mathlib" from
  git "https://github.com/leanprover-community/mathlib4" @ "v4.28.0"

abbrev hochsterOptions : Array LeanOption := #[
  ⟨`linter.tacticAnalysis.terminalToGrind, true⟩,
]

@[default_target]
lean_lib Hochster where
  globs := #[.one `Hochster, .submodules `Hochster]
  leanOptions := hochsterOptions

lean_lib Challenge where
  globs := #[.one `Challenge]

lean_lib Solution where
  globs := #[.one `Solution]
