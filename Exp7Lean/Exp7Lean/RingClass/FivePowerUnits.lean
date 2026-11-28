import Exp7Lean.ClassGroup.SeventyOneLocal

/-!
# The principal-generator ratio at every power of five

The order modulo twenty-five proved in `SeventyOneLocal` determines the
order at all higher powers of five. The lifting criterion below is applied
to an actual compatible family obtained from a Hensel root of
`X^2-X+18` in the five-adic integers.

These are local arithmetic statements. No ring-class Picard exact sequence
or identification of CM points is assumed or asserted here.
-/

namespace Exp7.K71Five

open QuadraticAlgebra Polynomial

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Reduction from a modulus at least twenty-five to twenty-five. -/
def reduce25 (n : ℕ) : (ZMod (5 ^ (n + 2)))ˣ →* (ZMod 25)ˣ :=
  ZMod.unitsMap (show 25 ∣ 5 ^ (n + 2) from
    pow_dvd_pow 5 (by omega : 2 ≤ n + 2))

/-- Cardinality of the local unit group at a positive level. -/
theorem units_card (n : ℕ) :
    Nat.card (ZMod (5 ^ (n + 1)))ˣ = 4 * 5 ^ n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5)]
  norm_num
  ring

/-- A fourth power whose residue is six modulo twenty-five is a full
generator of the principal-unit part at every higher level. -/
theorem fourth_power_order_of_reduce25 (n : ℕ) (u : (ZMod (5 ^ (n + 2)))ˣ)
    (hu : reduce25 n u = SeventyOneLocal.localRatio) :
    orderOf (u ^ 4) = 5 ^ (n + 1) := by
  let z : ℤ := ((u ^ 4 : (ZMod (5 ^ (n + 2)))ˣ) : ZMod (5 ^ (n + 2))).val
  have hz : (z : ZMod (5 ^ (n + 2))) = (u ^ 4 : (ZMod (5 ^ (n + 2)))ˣ) := by
    simp [z]
  have hz25 : (z : ZMod 25) = 6 := by
    calc
      (z : ZMod 25) = ZMod.castHom
          (show 25 ∣ 5 ^ (n + 2) from pow_dvd_pow 5 (by omega : 2 ≤ n + 2))
          (ZMod 25) (z : ZMod (5 ^ (n + 2))) := (map_intCast _ _).symm
      _ = ((reduce25 n (u ^ 4)) : ZMod 25) := by rw [hz]; rfl
      _ = ((SeventyOneLocal.localRatio ^ 4 : (ZMod 25)ˣ) : ZMod 25) := by
        rw [map_pow, hu]
      _ = 6 := SeventyOneLocal.localRatio_fourth.trans (by decide)
  have hzdiv : (25 : ℤ) ∣ z - 6 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (z - 6) 25).mp
    push_cast
    rw [hz25]
    ring
  obtain ⟨b, hb⟩ := hzdiv
  have hform : z = 1 + 5 * (1 + 5 * b) := by linarith
  have ha : ¬ (5 : ℤ) ∣ 1 + 5 * b := by
    rintro ⟨c, hc⟩
    omega
  rw [← orderOf_units, ← hz, hform]
  push_cast
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat]
    using ZMod.orderOf_one_add_mul_prime (by norm_num) (by norm_num)
      (1 + 5 * b) ha (n + 1)

/-- Every lift of the actual ratio modulo twenty-five has the full unit-group
order at every higher power of five. -/
theorem order_of_reduce25 (n : ℕ) (u : (ZMod (5 ^ (n + 2)))ˣ)
    (hu : reduce25 n u = SeventyOneLocal.localRatio) :
    orderOf u = 4 * 5 ^ (n + 1) := by
  have h20 : 20 ∣ orderOf u := by
    have h := orderOf_map_dvd (reduce25 n) u
    simpa [hu, SeventyOneLocal.localRatio_order] using h
  have h4 : 4 ∣ orderOf u := dvd_trans (by decide : 4 ∣ 20) h20
  have h5 : 5 ^ (n + 1) ∣ orderOf u := by
    rw [← fourth_power_order_of_reduce25 n u hu]
    exact orderOf_pow_dvd 4
  apply Nat.dvd_antisymm
  · have h := orderOf_dvd_natCard u
    change orderOf u ∣ Nat.card (ZMod (5 ^ ((n + 1) + 1)))ˣ at h
    rw [units_card] at h
    exact h
  · exact ((by norm_num : Nat.Coprime 4 5).pow_right (n + 1)).mul_dvd_of_dvd_of_dvd h4 h5

/-- A lift of the actual ratio generates the whole local unit group. -/
theorem generates_of_reduce25 (n : ℕ) (u : (ZMod (5 ^ (n + 2)))ˣ)
    (hu : reduce25 n u = SeventyOneLocal.localRatio) :
    Subgroup.zpowers u = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers,
    order_of_reduce25 n u hu]
  simpa [show n + 2 = (n + 1) + 1 by omega] using (units_card (n + 1)).symm

/-! ## An actual compatible root and unit-ratio family -/

private def rootPolynomial : Polynomial ℤ_[5] := X ^ 2 - X + C 18

private theorem rootPolynomial_eval (z : ℤ_[5]) :
    rootPolynomial.eval z = z ^ 2 - z + 18 := by simp [rootPolynomial]

/-- Hensel constructs the unique five-adic root in the residue class of twelve. -/
theorem existsUnique_omega :
    ∃! z : ℤ_[5], z ^ 2 - z + 18 = 0 ∧ (5 : ℤ_[5]) ∣ z - 12 := by
  have hv : rootPolynomial.eval (12 : ℤ_[5]) = 150 := by
    norm_num [rootPolynomial]
  have hd : rootPolynomial.derivative.eval (12 : ℤ_[5]) = 23 := by
    norm_num [rootPolynomial]
  have h23 : ‖(23 : ℤ_[5])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have h150 : ‖(150 : ℤ_[5])‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd _).mpr
    exact ⟨30, by norm_num⟩
  have hnorm : ‖rootPolynomial.aeval (12 : ℤ_[5])‖ <
      ‖rootPolynomial.derivative.aeval (12 : ℤ_[5])‖ ^ 2 := by
    simpa only [coe_aeval_eq_eval, hv, hd, h23, one_pow] using h150
  obtain ⟨z, hz, hclose, _, huniq⟩ :=
    hensels_lemma (p := 5) (F := rootPolynomial) (a := (12 : ℤ_[5])) hnorm
  simp only [coe_aeval_eq_eval, hd, h23] at hz hclose huniq
  refine ⟨z, ⟨by simpa only [rootPolynomial_eval] using hz,
    (PadicInt.norm_lt_one_iff_dvd _).mp hclose⟩, ?_⟩
  intro z' hz'
  exact huniq z' (by simpa only [rootPolynomial_eval] using hz'.1)
    ((PadicInt.norm_lt_one_iff_dvd _).mpr hz'.2)

/-- The specified root in the actual five-adic integers. -/
def omegaFive : ℤ_[5] := Classical.choose existsUnique_omega

theorem omegaFive_relation : omegaFive ^ 2 - omegaFive + 18 = 0 :=
  (Classical.choose_spec existsUnique_omega).1.1

theorem omegaFive_congr : (5 : ℤ_[5]) ∣ omegaFive - 12 :=
  (Classical.choose_spec existsUnique_omega).1.2

/-- The reductions of a single five-adic root, at all levels including zero. -/
def omegaResidue (n : ℕ) : ZMod (5 ^ n) := PadicInt.toZModPow n omegaFive

theorem omegaResidue_relation (n : ℕ) :
    omegaResidue n ^ 2 - omegaResidue n + 18 = 0 := by
  have h := congrArg (PadicInt.toZModPow n) omegaFive_relation
  simpa only [omegaResidue, map_add, map_sub, map_pow, map_ofNat, map_zero] using h

theorem omegaResidue_discriminant (n : ℕ) : (2 * omegaResidue n - 1) ^ 2 = -71 := by
  linear_combination 4 * omegaResidue_relation n

/-- The two conjugate roots remain distinct by a unit at every level. -/
theorem rootDifference_isUnit (n : ℕ) : IsUnit (2 * omegaResidue n - 1) := by
  have h71 : IsUnit (71 : ZMod (5 ^ n)) := by
    exact (ZMod.isUnit_iff_coprime 71 (5 ^ n)).mpr
      ((by decide : Nat.Coprime 71 5).pow_right n)
  apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [omegaResidue_discriminant]
  exact h71.neg

theorem omegaResidue_compatible (m n : ℕ) (h : m ≤ n) :
    ZMod.castHom (pow_dvd_pow 5 h) (ZMod (5 ^ m)) (omegaResidue n) =
      omegaResidue m := by
  exact PadicInt.cast_toZModPow m n h omegaFive

theorem omegaResidue_one : omegaResidue 1 = 2 := by
  obtain ⟨a, ha⟩ := omegaFive_congr
  have h := congrArg (PadicInt.toZModPow 1) ha
  change PadicInt.toZModPow 1 (omegaFive - 12) = PadicInt.toZModPow 1 (5 * a) at h
  simp only [map_sub, map_mul, map_ofNat] at h
  change omegaResidue 1 - (12 : ZMod 5) = (5 : ZMod 5) * _ at h
  apply sub_eq_zero.mp
  calc
    omegaResidue 1 - 2 = omegaResidue 1 - 12 := by congr 1
    _ = 5 * PadicInt.toZModPow 1 a := h
    _ = 0 := by rw [show (5 : ZMod (5 ^ 1)) = 0 by decide, zero_mul]

/-- The Hensel root agrees with the previously certified residue at twenty-five. -/
theorem omegaResidue_two : omegaResidue 2 = 12 := by
  have hcheck : ∀ z : ZMod 25, z ^ 2 - z + 18 = 0 →
      ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) z = 2 → z = 12 := by
    decide +kernel
  apply hcheck _ (omegaResidue_relation 2)
  simpa [omegaResidue_one] using omegaResidue_compatible 1 2 (by decide)

/-- The actual five-adic embedding of the maximal quadratic order. -/
def splitPadic : OK 71 →ₐ[ℤ] ℤ_[5] :=
  QuadraticAlgebra.lift ⟨omegaFive, by
    norm_num [aOf, zsmul_eq_mul]
    linear_combination omegaFive_relation⟩

@[simp] theorem splitPadic_omega : splitPadic ω = omegaFive := by
  simp [splitPadic, QuadraticAlgebra.lift_apply_apply]

/-- Reduction of the actual quadratic-order embedding at any conductor power. -/
def splitResidue (n : ℕ) : OK 71 →ₐ[ℤ] ZMod (5 ^ n) :=
  (PadicInt.toZModPow n).toIntAlgHom.comp splitPadic

@[simp] theorem splitResidue_omega (n : ℕ) : splitResidue n ω = omegaResidue n := by
  change PadicInt.toZModPow n (splitPadic ω) = omegaResidue n
  rw [splitPadic_omega]
  rfl

theorem splitResidue_compatible (m n : ℕ) (h : m ≤ n) :
    (ZMod.castHom (pow_dvd_pow 5 h) (ZMod (5 ^ m))).toIntAlgHom.comp (splitResidue n) =
      splitResidue m := by
  apply QuadraticAlgebra.algHom_ext
  simpa only [AlgHom.comp_apply, RingHom.toIntAlgHom_apply, splitResidue_omega] using
    omegaResidue_compatible m n h

theorem splitResidue_two : splitResidue 2 = SeventyOneLocal.split12 := by
  apply QuadraticAlgebra.algHom_ext
  rw [splitResidue_omega, omegaResidue_two, SeventyOneLocal.split12_omega]

/-- Both images of the principal seventh-power generator are actual units. -/
theorem principal_images_units : IsUnit (splitPadic SeventyOneLocal.alpha) ∧
    IsUnit (splitPadic (star SeventyOneLocal.alpha)) := by
  apply IsUnit.mul_iff.mp
  have he : splitPadic SeventyOneLocal.alpha * splitPadic (star SeventyOneLocal.alpha) =
      128 := by
    rw [← map_mul, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      AlgHom.commutes, SeventyOneLocal.norm_alpha]
    rfl
  rw [he]
  apply PadicInt.isUnit_iff.mpr
  exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)

def alphaUnit : ℤ_[5]ˣ := principal_images_units.1.unit

def alphaBarUnit : ℤ_[5]ˣ := principal_images_units.2.unit

@[simp] theorem coe_alphaUnit : (alphaUnit : ℤ_[5]) =
    splitPadic SeventyOneLocal.alpha := principal_images_units.1.unit_spec

@[simp] theorem coe_alphaBarUnit : (alphaBarUnit : ℤ_[5]) =
    splitPadic (star SeventyOneLocal.alpha) := principal_images_units.2.unit_spec

/-- The quotient of the two actual five-adic images of `10+omega`. -/
def ratioPadic : ℤ_[5]ˣ := alphaUnit / alphaBarUnit

/-- Reductions of one actual five-adic unit, hence a compatible arithmetic family. -/
def ratioAt (n : ℕ) : (ZMod (5 ^ n))ˣ :=
  Units.map (PadicInt.toZModPow n).toMonoidHom ratioPadic

theorem ratioAt_two : ratioAt 2 = SeventyOneLocal.localRatio := by
  have ha : Units.map (PadicInt.toZModPow 2).toMonoidHom alphaUnit =
      SeventyOneLocal.alpha12 := by
    apply Units.ext
    rw [Units.coe_map, coe_alphaUnit]
    change splitResidue 2 SeventyOneLocal.alpha = _
    rw [splitResidue_two]
    exact SeventyOneLocal.coe_alpha12.symm
  have hb : Units.map (PadicInt.toZModPow 2).toMonoidHom alphaBarUnit =
      SeventyOneLocal.alpha14 := by
    apply Units.ext
    rw [Units.coe_map, coe_alphaBarUnit]
    change splitResidue 2 (star SeventyOneLocal.alpha) = _
    rw [splitResidue_two]
    exact SeventyOneLocal.coe_alpha14.symm
  unfold ratioAt ratioPadic
  rw [_root_.map_div]
  exact congrArg₂ (· / ·) ha hb

theorem ratioAt_compatible (m n : ℕ) (h : m ≤ n) :
    ZMod.unitsMap (pow_dvd_pow 5 h) (ratioAt n) = ratioAt m := by
  apply Units.ext
  exact PadicInt.cast_toZModPow m n h (ratioPadic : ℤ_[5])

theorem ratioAt_one : ratioAt 1 = SeventyOneLocal.residueRatio := by
  have h := ratioAt_compatible 1 2 (by decide)
  change ZMod.unitsMap (by decide : 5 ∣ 25) (ratioAt 2) = ratioAt 1 at h
  rw [ratioAt_two] at h
  exact h.symm

theorem ratioAt_reduce25 (n : ℕ) :
    reduce25 n (ratioAt (n + 2)) = SeventyOneLocal.localRatio := by
  simpa only [reduce25, ratioAt_two] using ratioAt_compatible 2 (n + 2) (by omega)

/-- The actual principal-generator ratio has maximal order at every positive level. -/
theorem ratioAt_order (n : ℕ) : orderOf (ratioAt (n + 1)) = 4 * 5 ^ n := by
  cases n with
  | zero => simpa [ratioAt_one] using SeventyOneLocal.residueRatio_order
  | succ n => exact order_of_reduce25 n _ (ratioAt_reduce25 n)

/-- The actual ratio generates every local unit group in the five-power tower. -/
theorem ratioAt_generates (n : ℕ) : Subgroup.zpowers (ratioAt (n + 1)) = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ratioAt_order, units_card]

/-- Cyclic coordinates on the local unit group, with the arithmetic ratio as generator. -/
def unitCoordinates (n : ℕ) :
    Multiplicative (ZMod (4 * 5 ^ n)) ≃* (ZMod (5 ^ (n + 1)))ˣ :=
  zmodMulEquivOfGenerator (g := ratioAt (n + 1))
    (fun u => (ratioAt_generates n).ge (Subgroup.mem_top u)) (units_card n)

theorem unitCoordinates_one (n : ℕ) :
    unitCoordinates n (Multiplicative.ofAdd 1) = ratioAt (n + 1) := by
  simp [unitCoordinates]

end

end Exp7.K71Five
