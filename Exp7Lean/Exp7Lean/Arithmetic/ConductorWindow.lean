import Exp7Lean.Arithmetic.NormBounds
import Exp7Lean.Sieve.Bridge

/-! Existence of a split-prime exclusion witness throughout a conductor interval. -/

namespace Exp7.ConductorWindow

open Sieve SieveKernel

/-- The largest possible first coordinate at the lower endpoint stays too
small even when paired with the upper endpoint. Check every possible positive
second coordinate. -/
noncomputable def gap (lo hi p : ℕ) : Bool :=
  let H := 4 * p ^ 7
  allBelow (H / lo).sqrt fun j ↦
    let y := j + 1
    decide ((H - lo * y ^ 2).sqrt ^ 2 + hi * y ^ 2 < H)

theorem gap_excludes_norm {lo hi p q x y : ℕ} (hlo : 0 < lo)
    (hl : lo ≤ q) (hh : q ≤ hi) (hy : 0 < y) (hg : gap lo hi p = true) :
    4 * p ^ 7 ≠ x ^ 2 + q * y ^ 2 := by
  intro he
  have hyl := Nat.mul_le_mul_right (y ^ 2) hl
  have hyh := Nat.mul_le_mul_right (y ^ 2) hh
  have hle : y ^ 2 * lo ≤ 4 * p ^ 7 := by rw [mul_comm]; omega
  have hmax := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hlo).mpr hle)
  have h := allBelow_iff.mp hg (y - 1) (by omega)
  simp only [show y - 1 + 1 = y by omega, decide_eq_true_eq] at h
  have hx := Nat.pow_le_pow_left (Nat.le_sqrt'.mpr
    (show x ^ 2 ≤ 4 * p ^ 7 - lo * y ^ 2 by omega)) 2
  omega

theorem not_split_of_gap {lo hi p q : ℕ} (hE : IsExp7 q)
    (hlo : 0 < lo) (hl : lo ≤ q) (hh : q ≤ hi) (hp : p.Prime) (hpq : p < q)
    (hg : gap lo hi p = true) : ¬ Splits q p := by
  intro hs
  obtain ⟨x, y, w⟩ := hE.exists_normWitness hp hpq.ne hs
  exact gap_excludes_norm hlo hl hh w.y_pos hg w.equation

/-- Inverse of eight at an odd prime. The certificate checks its residue. -/
def invEight (p : ℕ) : ℕ := ((8 - p % 8) * p + 1) / 8

/-- A balanced union keeps intermediate bitmaps local to each subtree. -/
private def rootBits (base p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => 1 <<< (((p - (base + x * x) % p) * invEight p) % p)
  | n + 1, x => rootBits base p n x ||| rootBits base p n (x + 2 ^ n)

private theorem rootBits_witness {base p n x i : ℕ}
    (h : (rootBits base p n x).testBit i = true) :
    ∃ r : ℕ, ((p - (base + r * r) % p) * invEight p) % p = i := by
  induction n generalizing x with
  | zero =>
    exact ⟨x, by simpa only [rootBits, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq] using h⟩
  | succ n ih =>
    rw [rootBits, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (fun h ↦ ih h) (fun h ↦ ih h)

/-- One period of the indices surviving the square-root test at `p`. -/
def period (base p : ℕ) : ℕ :=
  (2 ^ p - 1) ^^^ rootBits base p p.log2 0

theorem period_keeps {base k q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hp2 : 2 < p)
    (hpq : p < q) (he : q = base + 8 * k) (hinv : 8 * invEight p ≡ 1 [MOD p])
    (hs : ¬ Splits q p) : (period base p).testBit (k % p) = true := by
  have hi := Nat.mod_lt k hp.pos
  simp only [period, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases hit : (rootBits base p p.log2 0).testBit (k % p) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx⟩ := rootBits_witness hit
    let a := base + x * x
    let b := p - a % p
    have hk : k ≡ b * invEight p [MOD p] := hx.symm
    have hc : q + x ^ 2 ≡ a + b * (8 * invEight p) [MOD p] := by
      rw [he]
      convert (hk.mul_left 8).add_left a using 1 <;> dsimp [a] <;> ring
    have hr := (hinv.mul_left b).add_left a
    simp only [mul_one] at hr
    have hz : (a + b) % p = 0 := by
      have hat := Nat.mod_lt a hp.pos
      rw [← Nat.mod_add_mod]
      change (a % p + (p - a % p)) % p = 0
      rw [show a % p + (p - a % p) = p by omega, Nat.mod_self]
    have hd : p ∣ q + x ^ 2 := Nat.dvd_of_mod_eq_zero (Eq.trans (hc.trans hr) hz)
    have hpx : ¬ p ∣ x := by
      intro h
      have hdiv := (Nat.dvd_add_left (dvd_pow h (by decide : 2 ≠ 0))).mp hd
      exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv)
    apply hs
    apply (splits_odd_iff q (by omega)).mpr
    have hc' : -(q : ℤ) ≡ (x : ℤ) ^ 2 [ZMOD (p : ℤ)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [sub_neg_eq_add, add_comm]
      exact_mod_cast hd
    rw [jacobiSym.mod_left' hc']
    apply jacobiSym.sq_one'
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr hpx).symm

/-- `phase` is the first index of the block in the global progression. -/
def pattern (p bits phase width : ℕ) : Pattern :=
  ⟨p, bits, phase % p, ((p + width) / p).log2 + 1⟩

theorem pattern_covers {p : ℕ} (hp : 0 < p) (bits phase width : ℕ) :
    (pattern p bits phase width).covers width := by
  refine ⟨hp, ?_⟩
  change phase % p + width ≤ p * 2 ^ (((p + width) / p).log2 + 1)
  have hd := Nat.lt_log2_self (n := (p + width) / p)
  have hm := (Nat.div_lt_iff_lt_mul hp).mp hd
  rw [mul_comm] at hm
  have := Nat.mod_lt phase hp
  omega

/-- A zero intersection certifies a split prime for every prime conductor
in the block. The certificate can be reused with separate norm bounds. -/
theorem block_forces_split {base phase width q i : ℕ} (hq : q.Prime)
    (he : q = base + 8 * (phase + i)) (hi : i < width) (rows : List (ℕ × ℕ))
    (hw : ∀ r ∈ rows, r.1.Prime ∧ 2 < r.1 ∧ r.1 < q ∧
      8 * invEight r.1 ≡ 1 [MOD r.1] ∧ r.2 = period base r.1)
    (empty : intersect (rows.map (fun r ↦ pattern r.1 r.2 phase width)) width = 0) :
    ∃ r ∈ rows, Splits q r.1 := by
  by_contra! hn
  have h := intersect_keeps (rows.map (fun r ↦ pattern r.1 r.2 phase width)) width i hi
  rw [empty] at h
  simp only [Nat.zero_testBit, Bool.false_eq_true] at h
  apply h
  · intro pat hpat
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpat
    exact pattern_covers (hw r hr).1.pos _ _ _
  · intro pat hpat
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hpat
    obtain ⟨hp, hp2, hpq, hinv, hrp⟩ := hw r hr
    change r.2.testBit ((phase % r.1 + i) % r.1) = true
    rw [Nat.mod_add_mod, hrp]
    exact period_keeps hq hp hp2 hpq he hinv (hn r hr)

/-- A prime with a verified residue table and a norm gap across the entire window. -/
structure Row (lo hi : ℕ) where
  p : ℕ
  bits : ℕ
  prime : p.Prime
  bounds : 2 < p ∧ p < lo
  inverse : 8 * invEight p ≡ 1 [MOD p]
  bits_eq : bits = period (lo + 3) p
  norm_gap : gap lo hi p = true

/-- Intersect the verified tables on a block of progression indices. -/
def block {lo hi : ℕ} (rows : List (Row lo hi)) (start width : ℕ) : ℕ :=
  intersect (rows.map fun r ↦ pattern r.p r.bits start width) width

/-- Every prime conductor congruent to three modulo eight in the window has
a split prime on the certified list. -/
theorem window_forces_split {lo hi q width blocks : ℕ} (hq : q.Prime) (h8 : q % 8 = 3)
    (hl : lo ≤ q) (hh : q ≤ hi) (h0 : lo % 8 = 0) (hw : 0 < width)
    (hsize : hi ≤ lo + 8 * (blocks * width)) (rows : List (Row lo hi))
    (hblocks : ∀ j < blocks, block rows (j * width) width = 0) :
    ∃ r ∈ rows, Splits q r.p := by
  let k := (q - lo) / 8
  have he : q = lo + 3 + 8 * k := by dsimp [k]; omega
  have hk : k < blocks * width := by omega
  have hj := (Nat.div_lt_iff_lt_mul hw).mpr hk
  have hi' := Nat.mod_lt k hw
  have he' : q = lo + 3 + 8 * (k / width * width + k % width) := by
    rwa [Nat.div_add_mod']
  let pairs := rows.map fun r ↦ (r.p, r.bits)
  have hx : intersect (pairs.map fun r ↦ pattern r.1 r.2 (k / width * width) width) width = 0 := by
    simpa [pairs, block, List.map_map, Function.comp_def] using hblocks _ hj
  obtain ⟨r, hr, hs⟩ := block_forces_split hq he' hi' pairs (by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact ⟨a.prime, a.bounds.1, lt_of_lt_of_le a.bounds.2 hl, a.inverse, a.bits_eq⟩) hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact ⟨a, ha, hs⟩

/-- The conductor bounds are the only hypotheses concerning the field. -/
theorem window_excludes {lo hi q width blocks : ℕ} (hl : lo ≤ q) (hh : q ≤ hi)
    (h0 : lo % 8 = 0) (hlarge : 512 < lo) (hw : 0 < width)
    (hsize : hi ≤ lo + 8 * (blocks * width)) (rows : List (Row lo hi))
    (hblocks : ∀ j < blocks, block rows (j * width) width = 0) : ¬ IsExp7 q := by
  intro hE
  obtain ⟨r, hr, hs⟩ := window_forces_split hE.1 (hE.mod_eight_of_large (by omega))
    hl hh h0 hw hsize rows hblocks
  exact not_split_of_gap hE (by omega) hl hh r.prime (lt_of_lt_of_le r.bounds.2 hl) r.norm_gap hs

end Exp7.ConductorWindow
