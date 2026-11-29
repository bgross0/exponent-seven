import Exp7Lean.Arithmetic.FirstRow.SplitBudgetData

/-! Simultaneous first-slice tests for all 426 primes in the band. -/

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Exp7.SplitBudget.Tables

open Lean

-- The membership test is performed only once per residue, independently of the
-- number of prime bases. Storing each packed mask separately bounds kernel caches.
private def packedBits (l bits : ℕ) (ps : List ℕ) : ℕ :=
  List.rec 0 (fun p _ acc ↦ Nat.add (Nat.shiftLeft acc 9) ((bits.testBit (p % l)).toNat)) ps

private theorem packedBits_eq {l k bits : ℕ} (hl : 0 < l)
    (valid : ∀ a : Fin l, bits.testBit a.val = fits l k a.val) (ps : List ℕ) :
    packedBits l bits ps = pack (fits l k) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := valid ⟨p % l, Nat.mod_lt _ hl⟩
    change bits.testBit (p % l) = fits l k (p % l) at h
    have he : fits l k (p % l) = fits l k p := by simp [fits]
    change (packedBits l bits ps <<< 9) + _ = 2 ^ 9 * pack (fits l k) ps + _
    rw [h, he, ih, Nat.shiftLeft_eq, Nat.mul_comm]

/-- Kernel-check both the small residue test and the 426 packed digits for each phase. -/
local macro "small_row " name:ident p:num : command => do
  let l := p.getNat
  let mut cmds := #[]
  let mut phases : Array (TSyntax `term) := #[]
  let mut values : Array (TSyntax `term) := #[]
  let mut eqs : TSyntaxArray ``Parser.Tactic.simpLemma := #[]
  let bases := (List.range' 19267 4181).filter fun n ↦ decide n.Prime
  for k in [:l] do
    if (List.range l).any (fun x ↦ (3 + 8*k + x*x) % l == 0) then continue
    let phase := quote k
    let bits := mkIdent (name.getId.appendAfter ("_bits" ++ toString k))
    let w := mkIdent (name.getId.appendAfter ("_mask" ++ toString k))
    let eqName := mkIdent (w.getId.appendAfter "_eq")
    let squares := (List.range l).map fun x ↦ (3 + 8*k + x*x) % l
    let table := (List.range l).foldl (fun b a ↦
      if squares.contains ((4*a^7) % l) then Nat.lor b (Nat.shiftLeft 1 a) else b) 0
    let packed := bases.foldr (fun a b ↦ (b <<< 9) + (table.testBit (a % l)).toNat) 0
    cmds := cmds.push (← `(private def $bits : ℕ := $(quote table)))
    cmds := cmds.push (← `(private def $w : ℕ := $(quote packed)))
    cmds := cmds.push (← `(private theorem $eqName : $w = pack (fits $p $phase) primes := by
      exact Eq.trans (by decide +kernel : $w = packedBits $p $bits primes)
        (packedBits_eq (by decide) (bits := $bits) (by decide +kernel) primes)))
    phases := phases.push phase
    values := values.push w
    eqs := eqs.push (← `(Parser.Tactic.simpLemma| $eqName:ident))
  let eqName := mkIdent (name.getId.appendAfter "_eq")
  cmds := cmds.push (← `(def $name : List ℕ := [$values,*]))
  cmds := cmds.push (← `(theorem $eqName : $name = row $p := by
    have hk : (List.range $p).filter (phaseOK $p) =
        [$phases,*] := by decide +kernel
    rw [row, hk]
    change [$values,*] = _
    simp only [List.map_cons, List.map_nil, $eqs,*]))
  return ⟨mkNullNode (cmds.map (·.raw))⟩

small_row r5 5
small_row r7 7
small_row r11 11
small_row r13 13
small_row r17 17
small_row r19 19
small_row r23 23
small_row r31 31
small_row r37 37
small_row r41 41
small_row r47 47
small_row r53 53

def early : List (List ℕ) := [r5, r7, r11, r13]
def late : List (List ℕ) := [r17, r19, r23, r31, r37, r41, r47, r53]
def tasks : Array ℕ := eval% (prefixes early (pack (fun _ ↦ true) primes)).toArray
theorem tasks_eq : tasks = (prefixes early (pack (fun _ ↦ true) primes)).toArray := by
  decide +kernel

end Exp7.SplitBudget.Tables
