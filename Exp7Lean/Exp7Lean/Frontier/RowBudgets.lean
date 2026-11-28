import Exp7Lean.Frontier.ConductorMass
import Exp7Lean.Numerics.Interval

/-! # Certified thresholds for the four finite inert prime-power sums -/

namespace Exp7.Frontier

open Real Exp7.Num

private def ch (x : RExpr) : RExpr := .div (.add (.exp x) (.exp (.neg x))) (.int 2)
private def sh (x : RExpr) : RExpr := .div (.sub (.exp x) (.exp (.neg x))) (.int 2)
private def sq (x : RExpr) : RExpr := .mul x x

section
local instance : Add RExpr := ⟨RExpr.add⟩
local instance : Sub RExpr := ⟨RExpr.sub⟩
local instance : Mul RExpr := ⟨RExpr.mul⟩
local instance : Div RExpr := ⟨RExpr.div⟩
local instance (n : ℕ) : OfNat RExpr n := ⟨.int n⟩

private lemma val_add (a b : RExpr) : (a + b).val = a.val + b.val := rfl
private lemma val_sub (a b : RExpr) : (a - b).val = a.val - b.val := rfl
private lemma val_div (a b : RExpr) : (a / b).val = a.val / b.val := rfl

private def budgetExpr (X k : ℕ) : RExpr :=
  let l := RExpr.log (.int X)
  let q := RExpr.int k * RExpr.log 10
  let a := 99 * l / 200
  let b := l / 200
  let n := 2*a - 2*b
  let d : RExpr := .rat 1 100
  let low := 4 * sq (ch (a*d) - 1) * sq (sh (b*d)) / (n * sq b * sq (sq d)) +
    16 * sq (sh (d * (a-b))) / n
  let tail := 4 * sq (1 + ch (a * (.rat 1 2))) * sq (ch (b * (.rat 1 2))) / (n * sq b)
  let h : RExpr := .rat (harmonic 30).num (harmonic 30).den
  q - RExpr.log .pi + ((.neg .gamma : RExpr) + .pi / 2 - 3 * RExpr.log 2) +
    14 / (3*n) + low * (q+1) +
    tail * (.rat 7321 12960000) * ((q - RExpr.log .pi + h - .gamma + 4) / 120)

private lemma budgetExpr_val (X k : ℕ) :
    (budgetExpr X k).val = requiredPrimeSum X (log ((10:ℝ)^k)) := by
  have hr : ((harmonic 30).num : ℝ) / (harmonic 30).den = (harmonic 30 : ℚ) := by
    rw [Rat.cast_def]
  simp only [budgetExpr, requiredPrimeSum, haarLowLoss, smoothTailConstant, psi34,
    sq, ch, sh, val_add, val_sub, val_div, RExpr.val,
    cosh_eq, sinh_eq, log_pow]
  push_cast
  rw [hr]
  ring

end

private lemma budget_lt {X k n : ℕ}
    (hc : ((RExpr.rat n 4).sub (budgetExpr X k)).isPos ctx20 = true) :
    requiredPrimeSum X (log (((10^k : ℕ) : ℝ))) < (n : ℝ)/4 := by
  have h := RExpr.lt_of_isPos ctx20_valid hc
  rw [budgetExpr_val] at h
  simpa [RExpr.val] using h

/-- In row order, sufficient lower bounds for the four real inert sums. -/
theorem requiredPrimeSum_bounds :
    requiredPrimeSum row19000.X (log row19000.Qmax) < 76 ∧
    requiredPrimeSum row30000.X (log row30000.Qmax) < 381/4 ∧
    requiredPrimeSum row100000.X (log row100000.Qmax) < 150 ∧
    requiredPrimeSum row1000000.X (log row1000000.Qmax) < 420 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (budget_lt (X := 19000) (k := 32) (n := 304) (by decide +kernel)).trans_le (by norm_num)
  · exact budget_lt (X := 30000) (k := 40) (n := 381) (by decide +kernel)
  · exact (budget_lt (X := 100000) (k := 60) (n := 600) (by decide +kernel)).trans_le (by norm_num)
  · exact (budget_lt (X := 1000000) (k := 162) (n := 1680)
      (by decide +kernel)).trans_le (by norm_num)

end Exp7.Frontier
