import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Eval
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise

/-! Finite residue tables for counting simultaneous first-slice norm equations. -/

set_option maxRecDepth 16384

namespace Exp7.SplitBudget

/-- One base-512 digit per prime. An intersection is bitwise AND, and reduction
modulo 511 counts the surviving digits whenever the list has fewer than 511 entries. -/
def pack (f : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | p :: ps => 2 ^ 9 * pack f ps + (f p).toNat

private theorem digit_lt (v : Bool) : v.toNat < 2 ^ 9 := by cases v <;> decide

theorem pack_and (f g : ℕ → Bool) (ps : List ℕ) :
    pack (fun p ↦ f p && g p) ps = pack f ps &&& pack g ps := by
  induction ps with
  | nil => simp [pack]
  | cons p ps ih =>
    simp only [pack]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    simp only [Nat.testBit_two_pow_mul_add _ (digit_lt _) j]
    split <;> rename_i hj
    · cases f p <;> cases g p <;> simp
    · simp [ih, Nat.testBit_and]

theorem count_pack (f : ℕ → Bool) (ps : List ℕ) (hs : ps.length < 511) :
    pack f ps % 511 = ps.countP f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.length_cons] at hs
    have h := ih (by omega)
    have hb := List.countP_le_length (p := f) (l := ps)
    simp only [pack, List.countP_cons]
    cases f p <;> simp [Nat.add_mod, Nat.mul_mod, h,
      Nat.mod_eq_of_lt (by omega : ps.countP f < 511),
      Nat.mod_eq_of_lt (by omega : ps.countP f + 1 < 511)]

/-- All possible residue choices at each small prime are considered. -/
def certify (limit : ℕ) : List (List ℕ) → ℕ → Bool
  | [], acc => decide (acc % 511 ≤ limit)
  | row :: rows, acc =>
    if acc % 511 ≤ limit then true else row.all (fun mask ↦ certify limit rows (acc &&& mask))

theorem certify_sound (ps : List ℕ) (hs : ps.length < 511) (f : ℕ → Bool)
    (limit : ℕ) (rows : List (List ℕ))
    (admissible : ∀ row ∈ rows, ∃ g : ℕ → Bool, pack g ps ∈ row ∧
      ∀ p ∈ ps, f p → g p) (g : ℕ → Bool) (hg : ∀ p ∈ ps, f p → g p)
    (ok : certify limit rows (pack g ps) = true) : ps.countP f ≤ limit := by
  induction rows generalizing g with
  | nil =>
    have h := of_decide_eq_true ok
    exact (List.countP_mono_left hg).trans ((count_pack g ps hs) ▸ h)
  | cons row rows ih =>
    simp only [certify] at ok
    split at ok
    · rename_i h
      exact (List.countP_mono_left hg).trans ((count_pack g ps hs) ▸ h)
    · obtain ⟨b, hb, hfb⟩ := admissible row List.mem_cons_self
      apply ih (fun r hr ↦ admissible r (List.mem_cons_of_mem _ hr)) (fun p ↦ g p && b p)
      · intro p hp hf
        simp [hg p hp hf, hfb p hp hf]
      · rw [pack_and]
        exact List.all_eq_true.mp ok _ hb

private def collect : ℕ → ℕ → List ℕ
  | 0, a => if a ≤ 23447 ∧ a.Coprime (Nat.factorial 153) then [a] else []
  | d + 1, a => collect d a ++ collect d (a + 2 ^ d)

private theorem mem_collect {p : ℕ} (d a : ℕ) :
    p ∈ collect d a ↔ a ≤ p ∧ p < a + 2 ^ d ∧ p ≤ 23447 ∧ p.Coprime (Nat.factorial 153) := by
  induction d generalizing a with
  | zero =>
    by_cases he : p = a
    · subst p
      by_cases good : a ≤ 23447 ∧ a.Coprime (Nat.factorial 153) <;> simp [collect, good]
    · by_cases good : a ≤ 23447 ∧ a.Coprime (Nat.factorial 153) <;>
        simp [collect, good, he] <;> omega
  | succ d ih =>
    simp only [collect, List.mem_append, ih, pow_succ]
    omega

/-- Enumerate a short prefix of residue choices before checking each remaining branch. -/
def prefixes : List (List ℕ) → ℕ → List ℕ
  | [], acc => [acc]
  | r :: rs, acc => r.flatMap (fun b ↦ prefixes rs (acc &&& b))

theorem prefixes_sound (ps : List ℕ) (f : ℕ → Bool) (rows : List (List ℕ))
    (admissible : ∀ r ∈ rows, ∃ g : ℕ → Bool, pack g ps ∈ r ∧ ∀ p ∈ ps, f p → g p)
    (g : ℕ → Bool) (hg : ∀ p ∈ ps, f p → g p) :
    ∃ a : ℕ → Bool, pack a ps ∈ prefixes rows (pack g ps) ∧ ∀ p ∈ ps, f p → a p := by
  induction rows generalizing g with
  | nil => exact ⟨g, by simp [prefixes], hg⟩
  | cons r rs ih =>
    obtain ⟨b, hb, hfb⟩ := admissible r List.mem_cons_self
    obtain ⟨a, ha, hfa⟩ := ih (fun t ht ↦ admissible t (List.mem_cons_of_mem _ ht))
      (fun p ↦ g p && b p) (fun p hp hf ↦ by simp [hg p hp hf, hfb p hp hf])
    rw [pack_and] at ha
    exact ⟨a, List.mem_flatMap.mpr ⟨_, hb, ha⟩, hfa⟩

/-- Every prime in the closed band, in increasing order. -/
def primes : List ℕ := eval% collect 13 19267

private theorem primes_eq : primes = collect 13 19267 := by decide +kernel

theorem mem_primes {p : ℕ} : p ∈ primes ↔ 19267 ≤ p ∧ p ≤ 23447 ∧ p.Prime := by
  rw [primes_eq, mem_collect]
  constructor
  · rintro ⟨ha, _, hb, hc⟩
    refine ⟨ha, hb, ?_⟩
    by_contra hn
    have hmin := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 154 ≤ p.minFac by omega) 2
    omega
  · rintro ⟨ha, hb, hp⟩
    exact ⟨ha, by omega, hb, hp.coprime_factorial_of_lt (by omega)⟩

theorem primes_length : primes.length = 426 := by decide +kernel

/-- A possible first coordinate modulo the auxiliary prime for q = 3 + 8k. -/
private def residueFits (l k a : ℕ) : Bool :=
  (List.range l).any fun x ↦ (3 + 8 * k + x ^ 2) % l == (4 * a ^ 7) % l

def fits (l k p : ℕ) : Bool := residueFits l k (p % l)

def phaseOK (l k : ℕ) : Bool :=
  !(List.range l).any (fun x ↦ (3 + 8*k + x*x) % l == 0)

def row (l : ℕ) : List ℕ :=
  ((List.range l).filter (phaseOK l)).map
    (fun k ↦ pack (fits l k) primes)

theorem primes_nodup : primes.Nodup :=
  (List.isChain_iff_pairwise.mp (by decide +kernel : primes.IsChain (· < ·))).nodup

end Exp7.SplitBudget
