import Exp7Lean.Arithmetic.ConductorWindow.Lower
import Exp7Lean.Arithmetic.ConductorWindow.Upper
import Exp7Lean.Fundamental

/-! Unconditional exclusions on the two closed endpoint windows of the first row. -/

namespace Exp7.ConductorWindow

private theorem witness_in_band {lo hi q width blocks firstP lastP : ℕ}
    (hq : q.Prime) (h8 : q % 8 = 3) (hl : lo ≤ q) (hh : q ≤ hi)
    (h0 : lo % 8 = 0) (hpos : 0 < lo) (hw : 0 < width)
    (hsize : hi ≤ lo + 8 * (blocks * width)) (rows : List (Row lo hi))
    (band : rows.all (fun r ↦ decide (firstP ≤ r.p ∧ r.p ≤ lastP)) = true)
    (clear : Clear rows width 0 blocks) :
    ∃ p : ℕ, p.Prime ∧ firstP ≤ p ∧ p ≤ lastP ∧ Splits q p ∧
      ∀ x y : ℕ, 0 < y → 4 * p ^ 7 ≠ x ^ 2 + q * y ^ 2 := by
  obtain ⟨r, hr, hs⟩ := window_forces_split hq h8 hl hh h0 hw hsize rows
    (fun j hj ↦ clear j (Nat.zero_le _) hj)
  have hb := of_decide_eq_true (List.all_eq_true.mp band r hr)
  exact ⟨r.p, r.prime, hb.1, hb.2, hs, fun _ _ hy ↦ gap_excludes_norm hpos hl hh hy r.norm_gap⟩

/-- Every candidate prime conductor in the lower window has a split prime whose
seventh-power norm equation has no solution with positive second coordinate. -/
theorem lower_split_witness {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 3)
    (hl : 39 * 10 ^ 29 ≤ q) (hh : q ≤ 39 * 10 ^ 29 + 2 ^ 34) :
    ∃ p : ℕ, p.Prime ∧ 19267 ≤ p ∧ p ≤ 19531 ∧ Splits q p ∧
      ∀ x y : ℕ, 0 < y → 4 * p ^ 7 ≠ x ^ 2 + q * y ^ 2 :=
  witness_in_band (width := 4194304) (blocks := 512) hq h8 hl hh (by decide) (by decide)
    (by decide) (by decide) Lower.rows (by decide +kernel) Lower.clear

/-- The corresponding upper window uses primes between 30593 and 30937. -/
theorem upper_split_witness {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 3)
    (hl : 10 ^ 32 - 2 ^ 34 ≤ q) (hh : q ≤ 10 ^ 32) :
    ∃ p : ℕ, p.Prime ∧ 30593 ≤ p ∧ p ≤ 30937 ∧ Splits q p ∧
      ∀ x y : ℕ, 0 < y → 4 * p ^ 7 ≠ x ^ 2 + q * y ^ 2 :=
  witness_in_band (width := 4194304) (blocks := 512) hq h8 hl hh (by decide) (by decide)
    (by decide) (by decide) Upper.rows (by decide +kernel) Upper.clear

/-- No exponent-seven conductor occurs in either closed window. -/
theorem endpoint_windows_exclude {q : ℕ}
    (where_q : (39 * 10 ^ 29 ≤ q ∧ q ≤ 39 * 10 ^ 29 + 2 ^ 34) ∨
      (10 ^ 32 - 2 ^ 34 ≤ q ∧ q ≤ 10 ^ 32)) : ¬ IsExp7 q := by
  rcases where_q with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · exact window_excludes (width := 4194304) (blocks := 512) hl hh (by decide) (by decide)
      (by decide) (by decide) Lower.rows
      (fun j hj ↦ Lower.clear j (Nat.zero_le _) hj)
  · exact window_excludes (width := 4194304) (blocks := 512) hl hh (by decide) (by decide)
      (by decide) (by decide) Upper.rows
      (fun j hj ↦ Upper.clear j (Nat.zero_le _) hj)

open QuadraticAlgebra in
/-- The intervals alone exclude exponent seven for a negative fundamental discriminant. -/
theorem fundamental_endpoint_windows_exclude (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hf : Int.IsFundamentalDiscr (discr a b)) (hn : discr a b < 0)
    (hwin : (39 * 10 ^ 29 ≤ (discr a b).natAbs ∧ (discr a b).natAbs ≤ 39 * 10 ^ 29 + 2 ^ 34) ∨
      (10 ^ 32 - 2 ^ 34 ≤ (discr a b).natAbs ∧ (discr a b).natAbs ≤ 10 ^ 32)) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q, hq, h4, hd⟩ := prime_discr_of_exponent_seven' a b hf hn he
  have hs : (discr a b).natAbs = q := by simp [hd]
  rw [hs] at hwin
  exact endpoint_windows_exclude hwin ((isExp7_iff_exponent hq h4 hd).mpr he)

end Exp7.ConductorWindow
