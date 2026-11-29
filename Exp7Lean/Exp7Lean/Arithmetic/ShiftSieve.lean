import Exp7Lean.Sieve.Bridge

/-! A sieve for the exceptional equality `q + s² = 4 p⁷` in the shifted norm test. -/

namespace Exp7.ForcedNormFactors.ShiftSieve

open Exp7.Sieve Exp7.SieveKernel

/-- Index `k` represents the odd shift `2*k+1`. -/
def width : ℕ := 5000000

private def filters : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def depth (l : ℕ) : ℕ := (width / l).log2 + 1

private theorem filters_ok : ∀ l ∈ filters,
    (l.Prime ∧ 3 ≤ l ∧ l ≤ 139 ∧ width ≤ l * 2 ^ depth l) := by decide +kernel

private noncomputable def period (a l : ℕ) : ℕ :=
  mkBits l (fun j ↦ condB a l ((2 * j + 1) % l))

/-- Stop as soon as no shift remains. A zero Euler residue is also rejected:
the conductor is assumed prime and exceeds each sieve prime. -/
private noncomputable def empty (a : ℕ) : List ℕ → ℕ → Bool
  | [], acc => Nat.beq acc 0
  | l :: ls, acc =>
    bif Nat.beq acc 0 then true else
      empty a ls (Nat.land acc (tile l (period a l) (depth l)))

private theorem keeps {a q k : ℕ} (heq : a = (2 * k + 1) ^ 2 + q) (hk : k < width)
    (hj : ∀ l ∈ filters, jacobiSym (-(q : ℤ)) l = -1) :
    ∀ (ls : List ℕ), ls ⊆ filters → ∀ acc : ℕ, acc.testBit k = true → empty a ls acc = false := by
  intro ls
  induction ls with
  | nil =>
    intro _ acc hbit
    have hne : acc ≠ 0 := by rintro rfl; simp at hbit
    exact Bool.eq_false_iff.mpr (fun ht ↦ hne (Nat.eq_of_beq_eq_true ht))
  | cons l ls ih =>
    intro hsub acc hbit
    have hmem := hsub List.mem_cons_self
    obtain ⟨hp, hl, _, hlen⟩ := filters_ok l hmem
    have hcond := condB_sound (y := 1) (by simpa using heq) hp hl
      (show ¬ l ∣ 1 from hp.not_dvd_one) (hj l hmem)
    have hmod : (2 * (k % l) + 1) % l = (2 * k + 1) % l :=
      (((Nat.mod_modEq k l).mul_left 2).add_right 1)
    have hb : (period a l).testBit (k % l) = true :=
      mkBits_testBit (Nat.mod_lt _ hp.pos) (hmod ▸ hcond)
    have htile := tile_keeps l _ (depth l) k hp.pos (lt_of_lt_of_le hk hlen) hb
    have hne : acc ≠ 0 := by rintro rfl; simp at hbit
    have hn : Nat.beq acc 0 = false :=
      Bool.eq_false_iff.mpr (fun ht ↦ hne (Nat.eq_of_beq_eq_true ht))
    simp only [empty, hn, Bool.cond_false]
    apply ih (List.Subset.trans (List.tail_subset (l :: ls)) hsub)
    simp [Nat.testBit_and, hbit, htile]

/-- Kernel-evaluated sieve over a consecutive range of candidate primes. -/
noncomputable def block (lo count : ℕ) : Bool :=
  allBelow count (fun i ↦ if lo + i ≤ 175 ∨ (lo + i).Coprime (Nat.factorial 175) then
    empty (4 * (lo + i) ^ 7) filters (2 ^ width - 1) else true)

theorem block_excludes {lo count p q k : ℕ} (hb : block lo count = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + count)
    (heq : 4 * p ^ 7 = (2 * k + 1) ^ 2 + q) (hk : k < width)
    (hinert : ∀ l : ℕ, l.Prime → 3 ≤ l → l ≤ 139 → jacobiSym (-(q : ℤ)) l = -1) :
    False := by
  have h := (allBelow_iff.mp hb) (p - lo) (by omega)
  have hsum : lo + (p - lo) = p := by omega
  have hpass : p ≤ 175 ∨ p.Coprime (Nat.factorial 175) := by
    by_cases hsmall : p ≤ 175
    · exact Or.inl hsmall
    · exact Or.inr (hp.coprime_iff_not_dvd.mpr (fun hdiv ↦ hsmall (hp.dvd_factorial.mp hdiv)))
  simp only [hsum, hpass, ite_true] at h
  have hj (l : ℕ) (hl : l ∈ filters) := hinert l (filters_ok l hl).1
    (filters_ok l hl).2.1 (filters_ok l hl).2.2.1
  have hi : (2 ^ width - 1).testBit k = true := by simp [hk]
  have bad := keeps heq hk hj filters (fun _ hmem ↦ hmem) _ hi
  simp_all

/-- Exhaustive blocks can be composed without repeating their computations. -/
def Covered (lo hi : ℕ) : Prop :=
  ∀ p q k : ℕ, lo ≤ p → p < hi → p.Prime → k < width →
    4 * p ^ 7 = (2 * k + 1) ^ 2 + q →
    (∀ l : ℕ, l.Prime → 3 ≤ l → l ≤ 139 → jacobiSym (-(q : ℤ)) l = -1) → False

theorem covered_block {lo count : ℕ} (h : block lo count = true) : Covered lo (lo + count) :=
  fun _ _ _ hl hh hp hk he hj ↦ block_excludes h hp hl hh he hk hj

theorem Covered.join {a b c : ℕ} (h : Covered a b) (h' : Covered b c) : Covered a c := by
  intro p q k ha hc hp hk he hj
  by_cases hb : p < b
  · exact h p q k ha hb hp hk he hj
  · exact h' p q k (by omega) hc hp hk he hj

end Exp7.ForcedNormFactors.ShiftSieve
