import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Kernel
import Lean

/-! Compact literals and bounded kernel verification of the prime-pair tables. -/

namespace Exp7.PrimePairs
open Lean

def packedRead (words : Table) (bits i : ℕ) : ℕ :=
  (words.read (i / 16) >>> (bits * (i % 16))) % 2^bits

private def combine (terms : Array (ℕ × TSyntax `term)) : MacroM (TSyntax `term) := do
  if terms.isEmpty then Macro.throwError "empty lookup table"
  let mut parts := terms
  while parts.size > 1 do
    let mut next := #[]
    for i in [:(parts.size + 1) / 2] do
      let (lo, left) := parts[2*i]!
      if 2*i+1 < parts.size then
        let (mid, right) := parts[2*i+1]!
        next := next.push (lo, ← `(Table.fork $(quote mid) $left $right))
      else
        next := next.push (lo, left)
    parts := next
  return parts[0]!.2

/-- Compile sixteen consecutive values into one word. The verifier separately
checks primality, factor products and every divisor rejection. -/
scoped macro "packed_words% " bits:num start:num "[" ns:num,* "]" : term => do
  let mut leaves := #[]
  let xs := ns.getElems
  for j in [:(xs.size + 15) / 16] do
    let mut word := 0
    for k in [:16] do
      if 16*j+k < xs.size then
        let v := xs[16*j+k]!.getNat
        if v ≥ 2^bits.getNat then Macro.throwError "entry exceeds the specified precision"
        word := word + (v <<< (bits.getNat*k))
    leaves := leaves.push (start.getNat/16+j, ← `(Table.leaf $(quote word)))
  combine leaves

/-- Alternating numerical keys and values. The interval proof supplies all lookup keys. -/
scoped macro "sparse_words% " "[" ns:num,* "]" : term => do
  let xs := ns.getElems
  if xs.size % 2 != 0 then Macro.throwError "unpaired entry"
  let mut leaves := #[]
  for i in [:xs.size/2] do
    leaves := leaves.push (xs[2*i]!.getNat, ← `(Table.leaf $(xs[2*i+1]!)))
  combine leaves

/-- Separate reductions for consecutive slices, followed by an exact covering proof. -/
scoped macro "check_slices " name:ident test:ident start:num stop:num chunk:num : command => do
  let mut cmds := #[]
  let mut proofs : Array (TSyntax `term) := #[]
  if chunk.getNat == 0 || stop.getNat ≤ start.getNat then Macro.throwError "empty check"
  let mut a := start.getNat
  while a < stop.getNat do
    let k := min chunk.getNat (stop.getNat - a)
    let id := mkIdent (name.getId.appendAfter ("_" ++ toString a))
    let lo := quote a
    let n := quote k
    cmds := cmds.push (← `(private theorem $id : RangeOK $test $lo ($lo+$n) :=
      RangeOK.slice (by decide +kernel)))
    proofs := proofs.push id
    a := a+k
  while proofs.size > 1 do
    let mut next := #[]
    for i in [:(proofs.size+1)/2] do
      let left := proofs[2*i]!
      if 2*i+1 < proofs.size then
        next := next.push (← `(RangeOK.join $left $(proofs[2*i+1]!)))
      else next := next.push left
    proofs := next
  let proof := proofs[0]!
  cmds := cmds.push (← `(theorem $name : RangeOK $test $start $stop := $proof))
  return ⟨mkNullNode (cmds.map (·.raw))⟩

end Exp7.PrimePairs
