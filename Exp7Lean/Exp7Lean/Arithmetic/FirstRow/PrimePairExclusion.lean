import Exp7Lean.Arithmetic.FirstRow.PrimePairs.Check
import Exp7Lean.Arithmetic.ConductorWindow
import Exp7Lean.Fundamental

/-! Two split primes can exclude exponent seven throughout the first conductor row. -/

namespace Exp7.PrimePairs

private theorem auxiliary_ok : ∀ l ∈ auxiliary, l.Prime ∧ (2 < l ∧ l ≤ 97) ∧
    (8 * ConductorWindow.invEight l ≡ 1 [MOD l]) ∧
    ∀ a : Fin l, (ConductorWindow.period 3 l).testBit a.val → SplitBudget.phaseOK l a.val := by
  decide +kernel

private theorem survives_of_exp {q : ℕ} (hE : IsExp7 q) (hl : floorQ ≤ q) :
    survives q = true := by
  unfold floorQ at hl
  have h8 := hE.mod_eight_of_large (by omega)
  simp only [survives, h8, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro l hmem
  obtain ⟨hp, ⟨hl2, h97⟩, hi, phase⟩ := auxiliary_ok l hmem
  apply phase ⟨_, Nat.mod_lt _ hp.pos⟩
  exact ConductorWindow.period_keeps hE.1 hp hl2 (by omega)
    (show q = 3 + 8 * (q / 8) by omega) hi (hE.no_split_le (X := 97) (by omega) hp h97)

/-- Two first-slice equations give a divisor of the fixed difference, with the
conductor recovered from the divisor and the complementary factor. -/
theorem common_divisor {p r q x u : ℕ} (hp : p < r)
    (hx : q + x ^ 2 = 4 * p ^ 7) (hu : q + u ^ 2 = 4 * r ^ 7) :
    ∃ d, d ∣ gapProduct p r ∧
      (let e := gapProduct p r / d
       d ≤ e ∧ (e - d) % 2 = 0 ∧ 4 * p ^ 7 - ((e - d) / 2) * ((e - d) / 2) = q) := by
  have h7 := Nat.pow_lt_pow_left hp (by decide : 7 ≠ 0)
  have hxu : x < u := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hsum := Nat.sub_add_cancel hxu.le
  have halg : (u-x)*(u+x) + x^2 = u^2 := by
    calc
      _ = (u-x)*((u-x+x)+x)+x^2 := by rw [hsum]
      _ = (u-x+x)^2 := by ring
      _ = u^2 := by rw [hsum]
  have he : gapProduct p r = (u-x)*(u+x) := by unfold gapProduct; omega
  refine ⟨u-x, ⟨u+x, he⟩, ?_⟩
  dsimp only
  rw [he, Nat.mul_div_cancel_left _ (by omega : 0 < u-x)]
  rw [pow_two] at hx
  have hs : (u+x)-(u-x) = 2*x := by omega
  rw [hs]
  simpa using (show u-x ≤ u+x ∧ 4*p^7 - x*x = q by omega)

/-- No two split primes in the first slice can be within ten of each other
or occur together in one of the five certified bands. -/
theorem separated {q p r : ℕ} (hE : IsExp7 q) (hl : floorQ ≤ q) (hh : q ≤ ceilingQ)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hsmall : r ^ 7 < q)
    (sp : Splits q p) (sr : Splits q r) : reach p < r := by
  by_contra! hreach
  have hrq : r < q := lt_of_le_of_lt (Nat.le_self_pow (by decide : 7 ≠ 0) r) hsmall
  obtain ⟨x, y, wx⟩ := hE.exists_normWitness hp (by omega) sp
  obtain ⟨u, v, wu⟩ := hE.exists_normWitness hr hrq.ne sr
  have hpow := Nat.pow_le_pow_left hpr.le 7
  obtain ⟨d, hd, hle, heven, hq⟩ := common_divisor hpr
    (wx.first_slice (by omega)) (wu.first_slice (by omega))
  have hsize := wx.conductor_le
  have hlo : 19200 ≤ p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p ≤ 19199 by omega) 7
    unfold floorQ at hl
    omega
  have hhi : r < 37300 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 7
    unfold ceilingQ at hh
    omega
  have rough_of {a : ℕ} (ha : a.Prime) (hb : 200 < a) : rough a = true :=
    Nat.beq_eq.mpr (ha.coprime_factorial_of_lt hb)
  have ok := baseCheck_sound (pairCoverage p hlo (by omega)) (rough_of hp (by omega))
    (rough_of hr (by omega)) (hl.trans hsize) (lt_of_lt_of_le hsmall hh) hpr hreach
  have reject := pairCheck_sound bank_primes ok hd
  have s := survives_of_exp hE hl
  simp [clear, hq, heven, not_lt.mpr hle, not_lt.mpr hl, not_lt.mpr hh,
    not_le.mpr hsmall, s] at reject

theorem split_spacing {q p r : ℕ} (hE : IsExp7 q) (hl : floorQ ≤ q) (hh : q ≤ ceilingQ)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (hsmall : r ^ 7 < q)
    (sp : Splits q p) (sr : Splits q r) : p + 10 < r :=
  lt_of_le_of_lt (Nat.le_max_left _ _) (separated hE hl hh hp hr hpr hsmall sp sr)

/-- The band follows the size of the conductor. Endpoints are inclusive. -/
def activeBand (q : ℕ) : ℕ × ℕ :=
  if q ≤ 2 * floorQ then (23001,23400) else if q ≤ 4 * floorQ then (25401,25800) else
  if q ≤ 8 * floorQ then (28101,28500) else if q ≤ 16 * floorQ then (31101,31500) else (34401,34800)

private theorem active_mem (q : ℕ) : activeBand q ∈ bands := by
  unfold activeBand
  split_ifs <;> decide

private theorem active_bounds {q : ℕ} (hl : floorQ ≤ q) (hh : q ≤ ceilingQ) :
    (activeBand q).2 ^ 7 < q ∧ q < 4 * (activeBand q).1 ^ 7 := by
  unfold activeBand floorQ ceilingQ at *
  split_ifs <;> norm_num at * <;> omega

private theorem band_reach {p : ℕ} {b : ℕ × ℕ} (hb : b ∈ bands) (h : b.1 ≤ p ∧ p ≤ b.2) :
    b.2 ≤ reach p := by
  let xs := bands.map (fun (a,c) ↦ if a ≤ p ∧ p ≤ c then c else 0)
  have hm : b.2 ∈ xs := List.mem_map.mpr ⟨b, hb, by
    change (if b.1 ≤ p ∧ p ≤ b.2 then b.2 else 0) = b.2
    exact ite_eq_left h⟩
  obtain ⟨m, he⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_mem hm)
  exact (show b.2 ≤ xs.max?.getD 0 by
    rw [he]; exact (List.max?_eq_some_iff.mp he).2 _ hm).trans (Nat.le_max_right _ _)

def bandPrimes (q : ℕ) : Finset ℕ :=
  (Finset.Icc (activeBand q).1 (activeBand q).2).filter Nat.Prime

/-- Every prime in the band passes the bare size test and lies in the first slice. -/
theorem active_prime_size {q p : ℕ} (hl : floorQ ≤ q) (hh : q ≤ ceilingQ)
    (hp : p ∈ bandPrimes q) : p ^ 7 < q ∧ q < 4 * p ^ 7 := by
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  obtain ⟨c,d⟩ := active_bounds hl hh
  exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_left b 7) c,
    lt_of_lt_of_le d (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 7))⟩

theorem active_prime_count (q : ℕ) : 34 ≤ (bandPrimes q).card := by
  have counts : ∀ b ∈ bands, 200 < b.1 ∧ b.2 < 40000 ∧
      34 ≤ ((Finset.Icc b.1 b.2).filter (fun p ↦ rough p = true)).card := by decide +kernel
  obtain ⟨hl,hh,hcount⟩ := counts _ (active_mem q)
  apply hcount.trans
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hm
  refine Finset.mem_filter.mpr ⟨hm, ?_⟩
  have hc : p.Coprime (Nat.factorial 200) := Nat.eq_of_beq_eq_true hr
  by_contra hn
  have hmin := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have := Nat.pow_le_pow_left (show 201 ≤ p.minFac by omega) 2
  omega

open Classical in
/-- At most one of the 34 or more primes in the selected interval can split. -/
theorem at_most_one {q : ℕ} (hE : IsExp7 q) (hl : floorQ ≤ q) (hh : q ≤ ceilingQ) :
    ((bandPrimes q).filter (Splits q)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro p r hp hr
  have no_pair {p r : ℕ} (hp : p ∈ bandPrimes q) (hr : r ∈ bandPrimes q)
      (sp : Splits q p) (sr : Splits q r) (hpr : p < r) : False := by
    have a := Finset.mem_filter.mp hp
    have b := Finset.mem_filter.mp hr
    have bound := (Finset.mem_Icc.mp b.1).2.trans (band_reach (active_mem q)
      (Finset.mem_Icc.mp a.1))
    exact (not_lt_of_ge bound)
      (separated hE hl hh a.2 b.2 hpr (active_prime_size hl hh hr).1 sp sr)
  obtain ⟨a,sp⟩ := Finset.mem_filter.mp hp
  obtain ⟨b,sr⟩ := Finset.mem_filter.mp hr
  exact le_antisymm (le_of_not_gt (no_pair b a sr sp)) (le_of_not_gt (no_pair a b sp sr))

open QuadraticAlgebra in
/-- Two actual split primes are a sufficient exclusion witness for a negative
fundamental discriminant. In the moving band only membership and splitting are needed. -/
theorem fundamental_pair_exclusion (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hf : Int.IsFundamentalDiscr (discr a b)) (hn : discr a b < 0)
    (hl : floorQ ≤ (discr a b).natAbs) (hh : (discr a b).natAbs ≤ ceilingQ)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (where_pair : (r ≤ p + 10 ∧ r ^ 7 < (discr a b).natAbs) ∨
      ((activeBand (discr a b).natAbs).1 ≤ p ∧ r ≤ (activeBand (discr a b).natAbs).2))
    (sp : Splits (discr a b).natAbs p) (sr : Splits (discr a b).natAbs r) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q,hq,h4,hd⟩ := prime_discr_of_exponent_seven' a b hf hn he
  have habs : (discr a b).natAbs = q := by simp [hd]
  rw [habs] at hl hh where_pair sp sr
  have hE := (isExp7_iff_exponent hq h4 hd).mpr he
  rcases where_pair with ⟨hgap,hs⟩ | ⟨hp0,hr1⟩
  · exact (not_lt_of_ge hgap) (split_spacing hE hl hh hp hr hpr hs sp sr)
  · have hreach := band_reach (active_mem q)
      (show (activeBand q).1 ≤ p ∧ p ≤ (activeBand q).2 by omega)
    have hs := lt_of_le_of_lt (Nat.pow_le_pow_left hr1 7) (active_bounds hl hh).1
    exact (not_lt_of_ge (hr1.trans hreach)) (separated hE hl hh hp hr hpr hs sp sr)

end Exp7.PrimePairs
