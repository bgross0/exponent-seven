import Exp7Lean.Arithmetic.FirstRow.SplitBudgetTables

/-! Check the simultaneous-splitting bound in separate residue cases. -/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Exp7.SplitBudget.Check

open Lean Tables

def Checked (start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → certify 10 late tasks[i]! = true

private theorem single {i : ℕ} (h : certify 10 late tasks[i]! = true) : Checked i (i + 1) := by
  intro j hlo hhi
  simpa [show j = i by omega] using h

private theorem join {a b c : ℕ} (h : Checked a b) (k : Checked b c) : Checked a c := by
  intro i ha hc
  by_cases hi : i < b
  · exact h i ha hi
  · exact k i (by omega) hc

/-- Separate declarations release reduction caches between the 180 prefix cases. -/
local macro " check_tasks " name:ident count:num : command => do
  let mut cmds := #[]
  let mut parts : Array (TSyntax `term) := #[]
  for i in [:count.getNat] do
    let id := mkIdent (name.getId.appendAfter ("_" ++ toString i))
    let j := quote i
    cmds := cmds.push (← `(private theorem $id : certify 10 late tasks[$j]! = true := by decide +kernel))
    parts := parts.push (← `(single $id))
  while parts.size > 1 do
    let mut next := #[]
    for i in [:(parts.size + 1) / 2] do
      let left := parts[2 * i]!
      if 2 * i + 1 < parts.size then
        next := next.push (← `(join $left $(parts[2 * i + 1]!)))
      else
        next := next.push left
    parts := next
  let proof := parts[0]!
  cmds := cmds.push (← `(theorem $name : Checked 0 $count := $proof))
  return ⟨mkNullNode (cmds.map (·.raw))⟩

check_tasks verified 180

end Exp7.SplitBudget.Check
