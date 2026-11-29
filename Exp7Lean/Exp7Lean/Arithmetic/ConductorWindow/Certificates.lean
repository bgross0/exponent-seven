import Exp7Lean.Arithmetic.ConductorWindow
import Mathlib.Tactic.Eval

/-! Construction of finite window certificates. Each materialized prime table
is equated to its definition by the kernel. Each progression block is checked
in a separate declaration. -/

namespace Exp7.ConductorWindow

def Clear {lo hi : ℕ} (rows : List (Row lo hi)) (width first past : ℕ) : Prop :=
  ∀ j, first ≤ j → j < past → block rows (j * width) width = 0

theorem Clear.single {lo hi width j : ℕ} {rows : List (Row lo hi)}
    (h : block rows (j * width) width = 0) : Clear rows width j (j + 1) := by
  intro i hl hh
  simpa [show i = j by omega] using h

theorem Clear.join {lo hi width a b c : ℕ} {rows : List (Row lo hi)}
    (h : Clear rows width a b) (k : Clear rows width b c) : Clear rows width a c := by
  intro j ha hc
  by_cases hj : j < b
  · exact h j ha hj
  · exact k j (by omega) hc

open Lean

/-- Provide concrete table values to the block checks and kernel proofs of each value. -/
scoped macro "window_rows " name:ident "(" lo:term "," hi:term ")" "[" ps:num,* "]" : command => do
  let mut cmds := #[]
  let mut names := #[]
  for p in ps.getElems do
    let id := mkIdent (name.getId.appendAfter ("_p" ++ toString p.getNat))
    cmds := cmds.push (← `(private def $id : Row $lo $hi where
      p := $p
      bits := eval% period ($lo + 3) $p
      prime := by norm_num
      bounds := by decide
      inverse := by decide
      bits_eq := by decide +kernel
      norm_gap := by decide +kernel))
    names := names.push id
  cmds := cmds.push (← `(def $name : List (Row $lo $hi) := [$names,*]))
  return ⟨mkNullNode (cmds.map (·.raw))⟩

/-- Assemble a consecutive range in a balanced tree. Each leaf checks a full bit intersection. -/
scoped macro "window_blocks " name:ident rows:ident "(" width:num "," count:num ")" : command => do
  unless 0 < count.getNat do Macro.throwError "expected a positive block count"
  let mut cmds := #[]
  let mut parts : Array (TSyntax `term) := #[]
  for i in [:count.getNat] do
    let id := mkIdent (name.getId.appendAfter ("_block" ++ toString i))
    let j := quote i
    cmds := cmds.push (← `(private theorem $id : block $rows ($j * $width) $width = 0 := by
      decide +kernel))
    parts := parts.push (← `(Clear.single $id))
  while parts.size > 1 do
    let mut next : Array (TSyntax `term) := #[]
    for i in [:(parts.size + 1) / 2] do
      let left := parts[2 * i]!
      if 2 * i + 1 < parts.size then
        let right := parts[2 * i + 1]!
        next := next.push (← `(Clear.join $left $right))
      else
        next := next.push left
    parts := next
  let result := parts[0]!
  cmds := cmds.push (← `(theorem $name : Clear $rows $width 0 $count := $result))
  return ⟨mkNullNode (cmds.map (·.raw))⟩

end Exp7.ConductorWindow
