import Exp7Lean.Frontier.SmoothedCubic
import Exp7Lean.Rows.InertSum
import Exp7Lean.Numerics.Interval
import Exp7Lean.Numerics.PrimeSum

/-! # Integer lower bounds for the inert sum of the smoothed cubic -/

namespace Exp7.Frontier

open Real Exp7.Num Exp7.Rows

private abbrev D : ℕ := 100000000000000000000

private def logBox (n : ℕ) : FI := FI.ofNats (logLo P20w n) (logHi P20w n)

private lemma logBox_has {n : ℕ} (hn : 1 ≤ n) : (logBox n).Has D (log n) :=
  FI.has_ofNats (logLo_le P20w_valid hn) (le_logHi P20w_valid hn)

private def sqrtBox (n : ℕ) : FI := FI.ofNats (max 1 (sqrtLo D 5 7 n)) (sqrtHi D 5 7 n)

private lemma sqrtBox_has {n : ℕ} (hn : 1 ≤ n) : (sqrtBox n).Has D (√(n : ℝ)) := by
  apply FI.has_ofNats _ (le_sqrtHi ..)
  rw [Nat.cast_max, max_le_iff]
  have h : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  exact ⟨by norm_num; linarith, sqrtLo_le ..⟩

/-- Enclose the increasing function `max(t - k/200, 0)^3` by cubing its two
integer endpoints. All knots are represented exactly at this scale. -/
private def cubeBox (t : FI) (k : ℤ) : FI :=
  let shift := k * (D / 200 : ℕ)
  ⟨ifloor ((max (t.lo - shift) 0)^3) (D^2 : ℕ),
   iceil ((max (t.hi - shift) 0)^3) (D^2 : ℕ)⟩

private lemma cubeBox_has {t : FI} {x : ℝ} (ht : t.Has D x) (k : ℤ) :
    (cubeBox t k).Has D (max (x - (k : ℝ)/200) 0 ^ 3) := by
  let s := k * (D / 200 : ℕ)
  have hs : (s : ℝ) = D * ((k : ℝ)/200) := by dsimp [s,D]; push_cast; ring
  have scale : (D : ℝ) * max (x - (k : ℝ)/200) 0 =
      max (D*x - (s : ℝ)) 0 := by rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub, hs]
  have lo := pow_le_pow_left₀ (le_max_right _ 0)
    (max_le_max_right 0 (sub_le_sub_right ht.1 (s : ℝ))) 3
  have hi := pow_le_pow_left₀ (le_max_right _ 0)
    (max_le_max_right 0 (sub_le_sub_right ht.2 (s : ℝ))) 3
  rw [← scale] at lo hi
  constructor
  · apply (ifloor_le _ (by decide : (0 : ℤ) < (D^2 : ℕ))).trans
    push_cast
    rw [div_le_iff₀ (by positivity)]
    convert lo using 1 <;> (dsimp [s, D]; push_cast; ring)
  · apply le_trans _ (le_iceil _ (by decide : (0 : ℤ) < (D^2 : ℕ)))
    push_cast
    rw [le_div_iff₀ (by positivity)]
    convert hi using 1 <;> (dsimp [s, D]; push_cast; ring)

private def twice (i : FI) := i.add i
private def diffBox (t : FI) (k : ℤ) : FI :=
  ((cubeBox t (k-2)).sub (twice (cubeBox t k))).add (cubeBox t (k+2))

private lemma diffBox_has {t : FI} {x : ℝ} (ht : t.Has D x) (k : ℤ) :
    (diffBox t k).Has D (rowCubeDifference x k) := by
  have h := FI.has_add (FI.has_sub (cubeBox_has ht (k-2))
    (FI.has_add (cubeBox_has ht k) (cubeBox_has ht k))) (cubeBox_has ht (k+2))
  convert h using 1 <;> first | rfl | (push_cast; unfold rowCubeDifference; ring)

private def kernelBox (t : FI) : FI :=
  let four (i : FI) := twice (twice i)
  let c := diffBox t 0
  let six := (four c).add (twice c)
  let numerator := (((diffBox t (-198)).neg.add (four (diffBox t (-99)))).sub six).add
    (four (diffBox t 99))
  (numerator.sub (diffBox t 198)).mul D (FI.ofRat D 250000 147)

private lemma kernelBox_has {t : FI} {x : ℝ} (ht : t.Has D x) :
    (kernelBox t).Has D (rowTruncatedCubic x) := by
  have four {i : FI} {y : ℝ} (h : i.Has D y) : (twice (twice i)).Has D (4*y) := by
    convert FI.has_add (FI.has_add h h) (FI.has_add h h) using 1 <;> first | rfl | ring
  have hc := diffBox_has ht 0
  have h := FI.has_mul (by decide : 0 < D) (FI.has_sub (FI.has_add (FI.has_sub
    (FI.has_add (FI.has_neg (diffBox_has ht (-198))) (four (diffBox_has ht (-99))))
    (FI.has_add (four hc) (FI.has_add hc hc))) (four (diffBox_has ht 99)))
    (diffBox_has ht 198)) (FI.has_ofRat D 250000 (by decide : 0 < 147))
  convert h using 1 <;> first | rfl | (norm_num [rowTruncatedCubic]; ring)

private def termBox (X p k : ℕ) : FI :=
  let n := p^k
  let lp := logBox p
  let v := ((FI.ofInt D k).mul D lp).div D (logBox X)
  let h := (lp.mul D (kernelBox v)).div D (sqrtBox n)
  if k % 2 = 0 then h else h.neg

noncomputable def rowTest (X : ℕ) (u : ℝ) : ℝ :=
  (smoothCorrelation (99 * log X / 200) (log X / 200) u).re

private lemma termBox_has {X p : ℕ} (hX : 1 < X) (hp : p.Prime)
    (hx : 0 < (logBox X).lo) (k : ℕ) :
    (termBox X p k).Has D (ppTerm (rowTest X) p k) := by
  have hl := logBox_has hp.one_le
  have harg := FI.has_div (by decide : 0 < D)
    (FI.has_mul (by decide : 0 < D) (FI.has_ofInt D k) hl) (logBox_has hX.le) hx
  have hn : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
  have hpos : 0 < (sqrtBox (p^k)).lo := by
    change (0 : ℤ) < ((max 1 (sqrtLo D 5 7 (p^k)) : ℕ) : ℤ)
    exact_mod_cast (show 0 < max 1 (sqrtLo D 5 7 (p^k)) by omega)
  have ht := FI.has_div (by decide : 0 < D)
    (FI.has_mul (by decide : 0 < D) hl (kernelBox_has harg)) (sqrtBox_has hn) hpos
  rw [termBox, ppTerm, rowTest, smoothCorrelation_row_eq_truncatedCubic hX, Nat.cast_pow, log_pow]
  push_cast at ht
  split_ifs with he
  · rw [Even.neg_one_pow (Nat.even_iff.mpr he), mul_one]
    exact ht
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega : k%2 = 1)), mul_neg_one]
    convert FI.has_neg ht using 1; ring

/-- Sum the lower endpoints for the successive powers of one prime.
Once the first omitted power is reached every following power is outside the row. -/
private def primeLo (X p : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | fuel+1, k => if p^k < X then (termBox X p k).lo + primeLo X p fuel (k+1) else 0

private lemma primeLo_le {X p : ℕ} (hX : 1 < X) (hp : p.Prime) (hx : 0 < (logBox X).lo)
    (fuel k : ℕ) : (primeLo X p fuel k : ℝ) ≤ D *
      ∑ i ∈ Finset.Ico k (k+fuel), if p^i < X then ppTerm (rowTest X) p i else 0 := by
  induction fuel generalizing k with
  | zero => simp [primeLo]
  | succ fuel ih =>
    rw [primeLo, show k+(fuel+1) = (k+1)+fuel by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show k < (k+1)+fuel by omega)
        (fun i ↦ if p^i < X then ppTerm (rowTest X) p i else 0)]
    split_ifs with h
    · rw [Int.cast_add, mul_add]
      exact add_le_add (termBox_has hX hp hx k).1 (ih (k+1))
    · have hz : ∀ i ∈ Finset.Ico (k+1) (k+1+fuel), ¬ p^i < X := by
        intro i hi
        exact not_lt.mpr ((not_lt.mp h).trans (Nat.pow_le_pow_right hp.pos (by
          have := (Finset.mem_Ico.mp hi).1; omega)))
      rw [Finset.sum_eq_zero (fun i hi ↦ by simp [hz i hi])]
      simp

/-- Above 1000, a composite up to one million has a divisor in 1000!.
This makes a single gcd sufficient to test each candidate in the large rows. -/
private def primeB (n : ℕ) : Bool :=
  if 1000 < n ∧ n ≤ 1000000 then Nat.beq (Nat.gcd n (Nat.factorial 1000)) 1
  else isPrimeB n

private lemma primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  unfold primeB
  split_ifs with h
  · rw [Nat.beq_eq]
    change n.Coprime (Nat.factorial 1000) ↔ n.Prime
    constructor
    · intro hc
      refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun d hd hds hdv ↦ ?_⟩
      have hs : n.sqrt ≤ 1000 := by
        have := Nat.sqrt_le_sqrt h.2
        exact this.trans (by decide +kernel)
      exact Nat.not_coprime_of_dvd_of_dvd (by omega) hdv
        (Nat.dvd_factorial (by omega) (hds.trans hs)) hc
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr (fun hdiv ↦ (not_le.mpr h.1) (hp.dvd_factorial.mp hdiv))
  · exact isPrimeB_iff n

/-- Integer lower endpoint on a half-open interval of prime bases. -/
def primeChunk (X start len : ℕ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0 (fun i acc ↦
    cond (primeB (start+i)) (Int.add acc (primeLo X (start+i) 19 1)) acc) len

private lemma primeChunk_eq (X start len : ℕ) :
    primeChunk X start len = ∑ p ∈ (Finset.Ico start (start+len)).filter Nat.Prime,
      primeLo X p 19 1 := by
  induction len with
  | zero => simp [primeChunk]
  | succ len ih =>
    rw [filter_prime_Ico_succ]
    change cond (primeB (start+len))
      (primeChunk X start len + primeLo X (start+len) 19 1) (primeChunk X start len) = _
    by_cases h : (start+len).Prime
    · simp [h, (primeB_iff _).mpr h, ih, add_comm]
    · have hb : primeB (start+len) = false := by rwa [← Bool.not_eq_true, primeB_iff]
      simp [h, hb, ih]

theorem primeChunk_split (X a m n : ℕ) :
    primeChunk X a (m+n) = primeChunk X a m + primeChunk X (a+m) n := by
  simp only [primeChunk_eq, Finset.sum_filter, Nat.add_assoc]
  exact (Finset.sum_Ico_consecutive _ (Nat.le_add_right a m)
    (by omega : a+m ≤ a+(m+n))).symm

/-- Join independently checked adjacent intervals, including their exact integer values. -/
theorem primeChunk_join {X a m n : ℕ} {l r : ℤ}
    (hl : primeChunk X a m = l) (hr : primeChunk X (a + m) n = r) :
    primeChunk X a (m + n) = l + r := by
  rw [primeChunk_split, hl, hr]

/-- A concrete integer comparison suffices for the real inert sum. Both cutoffs
on the exponents have been justified against the original von Mangoldt sum. -/
theorem inertSum_ge_of_primeChunk {X : ℕ} (hX : 1 < X) (hK : X ≤ 2 ^ 20)
    (hx : 0 < logLo P20w X) {n : ℕ}
    (h : (n : ℤ) * D ≤ 8 * primeChunk X 0 X) :
    (n : ℝ)/4 ≤ inertSum (rowTest X) X := by
  rw [inertSum_eq _ X 20 hK]
  have h₁ : (primeChunk X 0 X : ℝ) ≤ D *
      ∑ p ∈ (Finset.range X).filter Nat.Prime, ∑ k ∈ Finset.Ico 1 20,
        if p^k < X then ppTerm (rowTest X) p k else 0 := by
    rw [primeChunk_eq, Nat.zero_add, Nat.Ico_zero_eq_range, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    exact primeLo_le hX (Finset.mem_filter.mp hp).2 (by
      change (0 : ℤ) < (logLo P20w X : ℕ)
      exact_mod_cast hx) 19 1
  have h₂ := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h₂
  dsimp [D] at h₁ h₂
  linarith only [h₁, h₂]

end Exp7.Frontier
