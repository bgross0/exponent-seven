import Exp7Lean.Arithmetic.ShiftSieve

/-! Kernel checks for all possible prime bases in the exceptional seventh-power family.
Each block is a separate declaration so Lean can free its computation cache. -/

set_option Elab.async false

namespace Exp7.ForcedNormFactors.ShiftSieve

open Lean in
local macro "certify_blocks " result:ident " from " lower:num " to " upper:num
    " by " size:num : command => do
  let lo := lower.getNat
  let hi := upper.getNat
  let step := size.getNat
  unless lo < hi && 0 < step do
    Lean.Macro.throwError "expected a nonempty interval and a positive block size"
  let mut commands := #[]
  let mut parts : Array (TSyntax `term) := #[]
  for i in [:((hi - lo + step - 1) / step)] do
    let start := lo + i * step
    let blockName := mkIdent (result.getId.appendAfter s!"_block_{start}")
    let a := quote start
    let count := quote (min step (hi - start))
    commands := commands.push (← `(private theorem $blockName : block $a $count = true := by
      decide +kernel))
    parts := parts.push (← `(covered_block $blockName))
  let mut proof := parts[0]!
  for part in parts[1:] do
    proof ← `(Covered.join $proof $part)
  commands := commands.push (← `(
    /-- Every prime base in the half-open interval passes its full shifted-norm sieve. -/
    theorem $result : Covered $lower $upper := $proof))
  return ⟨mkNullNode (commands.map (·.raw))⟩

set_option maxRecDepth 4096 in
certify_blocks first_row_covered from 19238 to 30579 by 64

end Exp7.ForcedNormFactors.ShiftSieve
