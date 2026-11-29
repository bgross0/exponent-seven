import Exp7Lean.Arithmetic.FirstRow.SplitBudgetCheck
import Exp7Lean.Arithmetic.FirstRow.SplitResidueSamples
import Exp7Lean.Arithmetic.ConductorWindow
import Exp7Lean.Fundamental

/-! Restrictions on simultaneous splitting in fixed and moving bands of primes. -/

set_option Elab.async false
set_option maxRecDepth 16384

namespace Exp7.SplitBudget

theorem row_sound {q l : ℕ} (hE : IsExp7 q) (hlo : 39 * 10 ^ 29 ≤ q)
    (hl : l.Prime) (hb : 2 < l ∧ l ≤ 251)
    (hinv : 8 * ConductorWindow.invEight l ≡ 1 [MOD l])
    (phase : ∀ a : Fin l, (ConductorWindow.period 3 l).testBit a.val → phaseOK l a.val) :
    ∃ g : ℕ → Bool, pack g primes ∈ row l ∧ ∀ p ∈ primes, Splits q p → g p := by
  let k := q / 8
  have h8 := hE.mod_eight_of_large (by omega)
  have he : q = 3 + 8 * k := by dsimp [k]; omega
  have hmask := ConductorWindow.period_keeps hE.1 hl hb.1 (by omega) he hinv
    (hE.no_split_le (X := 251) (by omega) hl hb.2)
  refine ⟨fits l (k % l), List.mem_map.mpr ⟨k % l, List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.mod_lt _ hl.pos), phase ⟨_, Nat.mod_lt _ hl.pos⟩ hmask⟩, rfl⟩, ?_⟩
  intro p hp hsplit
  obtain ⟨_, hmax, hp'⟩ := mem_primes.mp hp
  obtain ⟨x, y, hw⟩ := hE.exists_normWitness hp' (by omega) hsplit
  have hpow := Nat.pow_le_pow_left hmax 7
  have hx := hw.first_slice (by omega)
  apply List.any_eq_true.mpr
  refine ⟨x % l, List.mem_range.mpr (Nat.mod_lt _ hl.pos), ?_⟩
  apply beq_iff_eq.mpr
  have hk := ((Nat.mod_modEq k l).mul_left 8).add_left 3
  have hx' := (Nat.mod_modEq x l).pow 2
  exact (hk.add hx').trans (by rw [← he, hx]; exact (((Nat.mod_modEq p l).pow 7).mul_left 4).symm)

end Exp7.SplitBudget

namespace Exp7.SplitBudget.Certificate

open Tables

private def moduli := [5, 7, 11, 13, 17, 19, 23, 31, 37, 41, 47, 53]

private theorem tables_eq : early ++ late = moduli.map row := by
  simp only [early, late, moduli, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    r5_eq, r7_eq, r11_eq, r13_eq, r17_eq, r19_eq, r23_eq, r31_eq, r37_eq, r41_eq, r47_eq, r53_eq]

private theorem moduli_ok : ∀ l ∈ moduli, l.Prime ∧ (2 < l ∧ l ≤ 251) ∧
    (8 * ConductorWindow.invEight l ≡ 1 [MOD l]) ∧
    ∀ a : Fin l, (ConductorWindow.period 3 l).testBit a.val → phaseOK l a.val := by decide +kernel

open Classical in
/-- At most ten of the 426 primes in the closed band can split for an
exponent-seven conductor above the first-row floor. There is no upper bound on q. -/
theorem at_most_ten {q : ℕ} (hE : IsExp7 q) (hlo : 39 * 10 ^ 29 ≤ q) :
    ((Finset.Icc 19267 23447).filter (fun p ↦ p.Prime ∧ Splits q p)).card ≤ 10 := by
  let f := fun p ↦ decide (Splits q p)
  have admissible : ∀ r ∈ early ++ late, ∃ g : ℕ → Bool, pack g primes ∈ r ∧
      ∀ p ∈ primes, f p → g p := by
    intro r hr
    rw [tables_eq] at hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hp, hb, hi, phase⟩ := moduli_ok l hl
    simpa [f] using row_sound hE hlo hp hb hi phase
  obtain ⟨g, hg, hfg⟩ := prefixes_sound primes f early
    (fun r hr ↦ admissible r (List.mem_append_left _ hr)) (fun _ ↦ true) (by simp)
  have hmem : pack g primes ∈ tasks := by simpa [tasks_eq] using hg
  obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hmem
  have hsize : tasks.size = 180 := by decide +kernel
  have hcheck := Check.verified i (Nat.zero_le _) (hsize ▸ hi)
  rw [getElem!_pos tasks i hi, he] at hcheck
  have hcount := certify_sound primes (by rw [primes_length]; decide) f 10 late
    (fun r hr ↦ admissible r (List.mem_append_right _ hr)) g hfg hcheck
  have hset : (Finset.Icc 19267 23447).filter (fun p ↦ p.Prime ∧ Splits q p) =
      primes.toFinset.filter (fun p ↦ Splits q p) := by
    ext p
    simp [mem_primes, and_assoc]
  rw [hset, List.Nodup.card_eq_countP primes_nodup]
  exact hcount

end Exp7.SplitBudget.Certificate

namespace Exp7.SplitBudget

def band : Finset ℕ := (Finset.Icc 19267 23447).filter Nat.Prime

private theorem band_eq : band = primes.toFinset := by
  ext p
  simp [band, mem_primes, and_assoc]

theorem band_card : band.card = 426 := by
  rw [band_eq, List.toFinset_card_of_nodup primes_nodup, primes_length]

/-- A surviving conductor forces a bias of at least 406 toward inert primes
in an interval entirely beyond the previously excluded least split prime range. -/
theorem character_sum_le {q : ℕ} (hE : IsExp7 q) (hlo : 39 * 10 ^ 29 ≤ q) :
    ∑ p ∈ band, jacobiSym (-(q : ℤ)) p ≤ -406 := by
  classical
  have hcount : (band.filter (Splits q)).card ≤ 10 := by
    simpa only [band, Finset.filter_filter] using Certificate.at_most_ten hE hlo
  have term (p : ℕ) (hp : p ∈ band) :
      jacobiSym (-(q : ℤ)) p = 2 * (if Splits q p then (1 : ℤ) else 0) - 1 := by
    rw [band_eq, List.mem_toFinset, mem_primes] at hp
    have hcop : (-(q : ℤ)).gcd p = 1 := by
      rw [Int.neg_gcd, Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes hE.1 hp.2.2).mpr (by omega)
    have hiff := splits_odd_iff q (show p ≠ 2 by omega)
    rcases jacobiSym.eq_one_or_neg_one hcop with h | h
    · simp [hiff.mpr h, h]
    · have hn : ¬ Splits q p := by intro hs; have := hiff.mp hs; omega
      simp [hn, h]
  calc
    _ = ∑ p ∈ band, (2 * (if Splits q p then (1 : ℤ) else 0) - 1) := Finset.sum_congr rfl term
    _ = 2 * ((band.filter (Splits q)).card : ℤ) - 426 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
      rw [Finset.sum_const, nsmul_one, band_card]
      exact congrArg₂ (fun (s : Finset ℕ) (n : ℤ) ↦ 2 * (s.card : ℤ) - n)
        (Finset.ext (fun p ↦ by simp only [Finset.mem_filter])) (by decide)
    _ ≤ -406 := by omega

open QuadraticAlgebra in
/-- Any better lower bound on this finite prime sum excludes exponent seven
for a negative fundamental discriminant of the indicated size. -/
theorem fundamental_exclusion (a b : ℤ) [IsDomain (QuadraticAlgebra ℤ a b)]
    (hf : Int.IsFundamentalDiscr (discr a b)) (hn : discr a b < 0)
    (hlo : 39 * 10 ^ 29 ≤ (discr a b).natAbs)
    (hsum : -406 < ∑ p ∈ band, jacobiSym (discr a b) p) :
    Monoid.exponent (ClassGroup (QuadraticAlgebra ℤ a b)) ≠ 7 := by
  intro he
  obtain ⟨q, hq, h4, hd⟩ := prime_discr_of_exponent_seven' a b hf hn he
  have habs : (discr a b).natAbs = q := by simp [hd]
  rw [habs] at hlo
  rw [hd] at hsum
  exact (not_lt_of_ge (character_sum_le ((isExp7_iff_exponent hq h4 hd).mpr he) hlo)) hsum

end Exp7.SplitBudget

namespace Exp7.SplitResidues

private theorem residues : ∀ a b x : Fin 9, a.val % 3 ≠ 0 → b.val % 3 = 1 →
    (a.val + x.val ^ 2) % 9 = (4 * b.val ^ 7) % 9 → a.val = (4 * b.val) % 9 := by
  decide +kernel

/-- All first-slice split primes congruent to one modulo three must agree in
one residue class modulo nine, determined by the conductor. -/
theorem split_mod_nine {q p : ℕ} (hE : IsExp7 q) (h3 : 3 < q) (hp : p.Prime)
    (hsize : p ^ 7 < q) (hp3 : p % 3 = 1) (hs : Splits q p) : q % 9 = (4 * p) % 9 := by
  have hpq : p ≠ q := by have := Nat.le_self_pow (by decide : 7 ≠ 0) p; omega
  obtain ⟨x, y, w⟩ := hE.exists_normWitness hp hpq hs
  have hx := w.first_slice (by omega)
  have hq3 : q % 3 ≠ 0 := by
    intro he
    have hd := Nat.dvd_of_mod_eq_zero he
    exact (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hE.1).mp hd)
  have heq : (q % 9 + (x % 9) ^ 2) % 9 = (4 * (p % 9) ^ 7) % 9 := by
    exact ((Nat.mod_modEq q 9).add ((Nat.mod_modEq x 9).pow 2)).trans
      (by rw [hx]; exact (((Nat.mod_modEq p 9).pow 7).mul_left 4).symm)
  have h := residues ⟨q % 9, Nat.mod_lt _ (by decide)⟩ ⟨p % 9, Nat.mod_lt _ (by decide)⟩
    ⟨x % 9, Nat.mod_lt _ (by decide)⟩
      (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hq3)
      (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using hp3) heq
  exact h.trans ((Nat.mod_modEq p 9).mul_left 4)

open Samples

/-- In the entire first row at least sixty-eight primes are inert even though every
one lies strictly between the bare norm cutoff and the top of the first slice. -/
theorem sixty_eight_nonsplit {q : ℕ} (hE : IsExp7 q)
    (hlo : 39 * 10 ^ 29 ≤ q) (hhi : q ≤ 10 ^ 32) :
    ∃ s : Finset ℕ, s.card = 68 ∧
      ∀ p ∈ s, p.Prime ∧ p ^ 7 < q ∧ q < 4 * p ^ 7 ∧ ¬ Splits q p := by
  let r : Fin 9 := ⟨q % 9, Nat.mod_lt _ (by decide)⟩
  suffices h : ∃ floor, floor ≤ q ∧ q ≤ 2 * floor ∧ Nonempty (Witness floor r.val) by
    obtain ⟨floor, hl, hh, ⟨w⟩⟩ := h
    refine ⟨w.values.toFinset, (List.toFinset_card_of_nodup w.distinct).trans w.size_eq, ?_⟩
    intro p hp
    obtain ⟨prime, hpow, hupper, h3, h9⟩ := w.valid (List.mem_toFinset.mp hp)
    refine ⟨prime, by omega, by omega, fun hs ↦ h9 ?_⟩
    exact (split_mod_nine hE (by omega) prime (by omega) h3 hs).symm
  by_cases h2 : q ≤ 2 * (39 * 10 ^ 29)
  · exact ⟨39 * 10 ^ 29, hlo, h2, f1 r⟩
  by_cases h4 : q ≤ 4 * (39 * 10 ^ 29)
  · exact ⟨2 * (39 * 10 ^ 29), by omega, h4, f2 r⟩
  by_cases h8 : q ≤ 8 * (39 * 10 ^ 29)
  · exact ⟨4 * (39 * 10 ^ 29), by omega, h8, f4 r⟩
  by_cases h16 : q ≤ 16 * (39 * 10 ^ 29)
  · exact ⟨8 * (39 * 10 ^ 29), by omega, h16, f8 r⟩
  exact ⟨16 * (39 * 10 ^ 29), by omega, by omega, f16 r⟩

end Exp7.SplitResidues
