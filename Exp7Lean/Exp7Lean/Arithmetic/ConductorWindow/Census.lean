import Exp7Lean.Arithmetic.ConductorWindow.Certificates
import Exp7Lean.Fundamental

/-! A fully checked interval immediately after the 64 CRT periods in EKN Algorithm 5. -/

set_option Elab.async false
set_option maxRecDepth 65536

namespace Exp7.ConductorWindow.Census

/-- The first integer beyond the search grid in EKN Algorithm 5. -/
abbrev first : ℕ := 64 * (16 * 255255 * 392863 * 3065857)
abbrev last : ℕ := first + 2 ^ 34

window_rows rows (first, last) [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

window_blocks clear rows (4194304, 512)

/-- Every eligible prime conductor in the entire interval has a split prime at most 127. -/
theorem small_split {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 3) (hl : first ≤ q) (hh : q ≤ last) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 127 ∧ Splits q p := by
  obtain ⟨r, hr, hs⟩ := window_forces_split (width := 4194304) (blocks := 512)
    hq h8 hl hh (by decide) (by decide) (by decide) rows (fun j hj ↦ clear j (Nat.zero_le _) hj)
  have bound : rows.all (fun x ↦ decide (x.p ≤ 127)) = true := by decide +kernel
  exact ⟨r.p, r.prime, of_decide_eq_true (List.all_eq_true.mp bound r hr), hs⟩

theorem excluded {q : ℕ} (hl : first ≤ q) (hh : q ≤ last) : ¬ IsExp7 q := by
  intro he
  have large : 4 * 127 ^ 7 < q := lt_of_lt_of_le (by decide : 4 * 127 ^ 7 < first) hl
  obtain ⟨p, hp, hb, hs⟩ := small_split he.1 (he.mod_eight_of_large (by omega)) hl hh
  exact he.no_split_le large hp hb hs

open QuadraticAlgebra in
theorem fundamental_excluded (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hf : Int.IsFundamentalDiscr (discr a b)) (hn : discr a b < 0)
    (hl : first ≤ (discr a b).natAbs) (hh : (discr a b).natAbs ≤ last) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q, hq, h4, hd⟩ := prime_discr_of_exponent_seven' a b hf hn he
  have eq : (discr a b).natAbs = q := by simp [hd]
  rw [eq] at hl hh
  exact excluded hl hh ((isExp7_iff_exponent hq h4 hd).mpr he)

end Exp7.ConductorWindow.Census
