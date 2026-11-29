import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases

/-! Moving-band prime samples for the five conductor intervals. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.SplitResidues.Samples

structure Witness (floor r : ℕ) where
  values : List ℕ
  distinct : values.Nodup
  size_eq : values.length = 68
  checked : ∀ p ∈ values, (2 ≤ p ∧ p < 42000 ∧ p.Coprime (Nat.factorial 205)) ∧
    p ^ 7 < floor ∧ 2 * floor < 4 * p ^ 7 ∧ p % 3 = 1 ∧ (4 * p) % 9 ≠ r

theorem Witness.valid {floor r p : ℕ} (w : Witness floor r) (hp : p ∈ w.values) :
    p.Prime ∧ p ^ 7 < floor ∧ 2 * floor < 4 * p ^ 7 ∧ p % 3 = 1 ∧ (4 * p) % 9 ≠ r := by
  obtain ⟨⟨hlo, hhi, hcop⟩, rest⟩ := w.checked _ hp
  refine ⟨?_, rest⟩
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hcop
  have := Nat.pow_le_pow_left (show 206 ≤ p.minFac by omega) 2
  omega

private def sample (floor r : ℕ) : List ℕ :=
  ((List.range' 19267 22000).filter fun p ↦
    decide (p % 3 = 1 ∧ (4 * p) % 9 ≠ r ∧ p ^ 7 < floor ∧ 2 * floor < 4 * p ^ 7 ∧ p.Prime)).take 68

/-- The sampled integers are only suggestions. Every size, prime, congruence,
and both seventh-power inequalities are checked on the materialized list. -/
local macro "sample_floor " name:ident floor:term : command => do
  let mut cmds := #[]
  let mut parts : Array (Lean.TSyntax `term) := #[]
  for i in [:9] do
    let id := Lean.mkIdent (name.getId.appendAfter ("_" ++ toString i))
    let r := Lean.quote i
    cmds := cmds.push (← `(private def $id : Witness $floor $r where
      values := eval% sample $floor $r
      distinct := by decide +kernel
      size_eq := by decide +kernel
      checked := by decide +kernel))
    parts := parts.push (← `($id))
  cmds := cmds.push (← `(theorem $name (r : Fin 9) : Nonempty (Witness $floor r.val) := by
    fin_cases r <;> first | exact ⟨$(parts[0]!)⟩ | exact ⟨$(parts[1]!)⟩ | exact ⟨$(parts[2]!)⟩
                          | exact ⟨$(parts[3]!)⟩ | exact ⟨$(parts[4]!)⟩ | exact ⟨$(parts[5]!)⟩
                          | exact ⟨$(parts[6]!)⟩ | exact ⟨$(parts[7]!)⟩ | exact ⟨$(parts[8]!)⟩))
  return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩

sample_floor f1 (39 * 10 ^ 29)
sample_floor f2 (2 * (39 * 10 ^ 29))
sample_floor f4 (4 * (39 * 10 ^ 29))
sample_floor f8 (8 * (39 * 10 ^ 29))
sample_floor f16 (16 * (39 * 10 ^ 29))

end Exp7.SplitResidues.Samples
