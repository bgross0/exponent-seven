import Exp7Lean.Arithmetic.FirstRow.SplitBudgetData
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Data.Nat.Prime.Basic

/-! Integer certificates for simultaneous first-slice norm equations. -/

namespace Exp7.PrimePairs

/-- A lookup in an untrusted table. Every returned factorization is checked. -/
inductive Table where
  | leaf (word : ℕ)
  | fork (pivot : ℕ) (left right : Table)

def Table.read (key : ℕ) : Table → ℕ
  | .leaf w => w
  | .fork m l r => bif Nat.blt key m then l.read key else r.read key

/-- Twenty-four bits per prime-power entry, with the exponent in the low five.
A truncated or incorrect list still has to pass the product equality. -/
def unpack : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, w => bif Nat.beq w 0 then [] else
    ((w % 2^24) / 32, w % 32) :: unpack n (w / 2^24)

def value (words : Table) (i : ℕ) : ℕ :=
  ((words.read (i / 16) >>> (128 * (i % 16))) % 2^128)

def expand (v : ℕ → ℕ) (fs : List (ℕ × ℕ)) := fs.map fun (i,e) ↦ (v i,e)

def primeStep (v : ℕ → ℕ) (w i : ℕ) : Bool :=
  let fs := unpack 20 (w / 65536)
  Nat.beq (v i) 2 || (fs.all (fun f ↦ Nat.blt f.1 i) &&
    Mathlib.Tactic.Primality.lucasCheck (v i) (w % 65536) (expand v fs))

theorem primeStep_sound {v : ℕ → ℕ} {w i : ℕ} (ok : primeStep v w i = true)
    (prev : ∀ j < i, (v j).Prime) : (v i).Prime := by
  simp only [primeStep, Bool.or_eq_true, Bool.and_eq_true] at ok
  rcases ok with h | ⟨ord, check⟩
  · rw [Nat.eq_of_beq_eq_true h]; exact Nat.prime_two
  · apply Mathlib.Tactic.Primality.prime_of_lucasCheck _ check
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact prev _ (Nat.blt_eq.mp (List.all_eq_true.mp ord _ hg))

theorem prime_bank_sound {v witness : ℕ → ℕ} {n : ℕ}
    (checks : ∀ i < n, primeStep v (witness i) i = true) :
    ∀ i < n, (v i).Prime := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    exact primeStep_sound (checks i hi) (fun j hj ↦ ih j hj (hj.trans hi))

def product (fs : List (ℕ × ℕ)) := (fs.map (fun f ↦ f.1 ^ f.2)).prod

def divisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: fs =>
    let ds := divisors fs
    (List.range (e+1)).flatMap fun k ↦ ds.map (fun d ↦ p ^ k * d)

theorem mem_divisors {fs : List (ℕ × ℕ)} (pr : ∀ f ∈ fs, f.1.Prime)
    {d : ℕ} (hd : d ∣ product fs) : d ∈ divisors fs := by
  induction fs generalizing d with
  | nil =>
    have h : d = 1 := Nat.dvd_one.mp hd
    simp [h, divisors]
  | cons f fs ih =>
    rcases f with ⟨p,e⟩
    change d ∣ p ^ e * product fs at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (pr _ List.mem_cons_self)).mp ha
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨b,ih (fun f hf ↦ pr f (List.mem_cons_of_mem _ hf)) hb,rfl⟩⟩

def floorQ : ℕ := 39 * 10^29
def ceilingQ : ℕ := 10^32

def auxiliary : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def survives (q : ℕ) : Bool :=
  q % 8 == 3 && auxiliary.all (fun l ↦ SplitBudget.phaseOK l (q / 8 % l))

def gapProduct (p r : ℕ) := 4 * (r^7 - p^7)

def clear (p r d : ℕ) : Bool :=
  let e := gapProduct p r / d
  let x := (e-d) / 2
  let q := 4*p^7-x*x
  decide (e < d ∨ (e-d) % 2 ≠ 0 ∨ q < floorQ ∨ ceilingQ < q ∨ q ≤ r^7) || !survives q

def pairCheck (bank fsTable : Table) (n p r : ℕ) : Bool :=
  let fs := unpack 20 (fsTable.read (65536*p+r))
  let factors := expand (value bank) fs
  fs.all (fun f ↦ Nat.blt f.1 n) && Nat.beq (product factors) (gapProduct p r) &&
    (divisors factors).all (clear p r)

theorem pairCheck_sound {bank rows : Table} {n p r d : ℕ}
    (hpr : ∀ i < n, (value bank i).Prime) (h : pairCheck bank rows n p r = true)
    (hd : d ∣ gapProduct p r) : clear p r d = true := by
  simp only [pairCheck, Bool.and_eq_true] at h
  obtain ⟨⟨bounds, prod⟩, tests⟩ := h
  apply List.all_eq_true.mp tests
  apply mem_divisors
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact hpr _ (Nat.blt_eq.mp (List.all_eq_true.mp bounds _ hg))
  · rwa [Nat.eq_of_beq_eq_true prod]

/-- Five intervals of 400 integers, with the first coordinate in the first slice
and the elementary size bound permitting every prime throughout each conductor row. -/
def bands : List (ℕ × ℕ) :=
  [(23001,23400),(25401,25800),(28101,28500),(31101,31500),(34401,34800)]

def reach (p : ℕ) : ℕ :=
  max (p+10) ((bands.map fun (a,b) ↦ if a ≤ p ∧ p ≤ b then b else 0).max?.getD 0)

def rough (p : ℕ) : Bool := Nat.beq (p.gcd (Nat.factorial 200)) 1

def baseCheck (bank rows : Table) (n p : ℕ) : Bool :=
  if !rough p || decide (4*p^7 < floorQ) then true else
    (List.range (reach p-p)).all fun j ↦
      let r := p+1+j
      !rough r || decide (ceilingQ ≤ r^7) || pairCheck bank rows n p r

theorem baseCheck_sound {bank rows : Table} {n p r : ℕ} (hc : baseCheck bank rows n p = true)
    (hp : rough p = true) (hr : rough r = true) (hs : floorQ ≤ 4 * p ^ 7)
    (hsmall : r ^ 7 < ceilingQ) (hpr : p < r) (hh : r ≤ reach p) :
    pairCheck bank rows n p r = true := by
  simp only [baseCheck, hp, Bool.not_true, decide_eq_false (by omega : ¬ 4*p^7 < floorQ),
    Bool.or_self, Bool.false_eq_true, ite_false] at hc
  have h := List.all_eq_true.mp hc (r-p-1) (List.mem_range.mpr (by omega))
  simpa [show p+1+(r-p-1)=r by omega,hr,show ¬ ceilingQ ≤ r^7 by omega] using h

def RangeOK (test : ℕ → Bool) (a b : ℕ) := ∀ i, a ≤ i → i < b → test i = true

theorem RangeOK.slice {test : ℕ → Bool} {a size : ℕ}
    (ok : (List.range' a size).all test = true) : RangeOK test a (a+size) := by
  intro i hi hj
  exact List.all_eq_true.mp ok i (List.mem_range'_1.mpr ⟨hi,hj⟩)

theorem RangeOK.join {f : ℕ → Bool} {a b c : ℕ} (h : RangeOK f a b) (k : RangeOK f b c) :
    RangeOK f a c := by
  intro i ha hc
  by_cases hi : i < b
  · exact h i ha hi
  · exact k i (by omega) hc

end Exp7.PrimePairs
