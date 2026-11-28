import Exp7Lean.RingClass.Split71
import Exp7Lean.RingClass.SplitSubmodules
import Exp7Lean.RingClass.Relative71
import Exp7Lean.RingClass.ClassMap71

/-!
# Actual ring-class groups in the five-power tower of discriminant -71

The relative Picard kernel is explicitly identified with the local unit
group, using the actual conductor square. This module combines that
identification with extension to the proved maximal-order class group.
No ring-class number or cyclicity is supplied as a hypothesis.
-/

namespace Exp7.K71RingClass

open K71Order K71Five

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- The actual relative Picard kernel is the residue-unit group, with its
orientation fixed by the two conjugate splitting maps. -/
def kernelCoordinates (n : ℕ) :
    (ZMod (5 ^ n))ˣ ≃* CommRing.relPic (order (5 ^ n)) (OK 71) :=
  (K71Split.splitData n).unitsEquiv.trans (K71Relative.kernelEquiv (5 ^ n))

/-- The size of the actual relative kernel, including conductor one. -/
theorem kernel_card_totient (n : ℕ) :
    Nat.card (CommRing.relPic (order (5 ^ n)) (OK 71)) = Nat.totient (5 ^ n) := by
  rw [← Nat.card_congr (kernelCoordinates n).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- The actual relative kernel has `4*5^n` elements at conductor `5^(n+1)`. -/
theorem kernel_card (n : ℕ) :
    Nat.card (CommRing.relPic (order (5 ^ (n + 1))) (OK 71)) = 4 * 5 ^ n := by
  rw [← Nat.card_congr (kernelCoordinates (n + 1)).toEquiv, units_card]

/-- Explicit cyclic coordinates on the actual relative Picard kernel. -/
def cyclicKernelCoordinates (n : ℕ) :
    Multiplicative (ZMod (4 * 5 ^ n)) ≃*
      CommRing.relPic (order (5 ^ (n + 1))) (OK 71) :=
  (unitCoordinates n).trans (kernelCoordinates (n + 1))

/-- The kernel generator comes from the actual principal-generator ratio. -/
def kernelGenerator (n : ℕ) :
    CommRing.relPic (order (5 ^ (n + 1))) (OK 71) :=
  kernelCoordinates (n + 1) (ratioAt (n + 1))

@[simp] theorem cyclicKernelCoordinates_one (n : ℕ) :
    cyclicKernelCoordinates n (Multiplicative.ofAdd (1 : ZMod (4 * 5 ^ n))) =
      kernelGenerator n := by
  simp [cyclicKernelCoordinates, kernelGenerator, unitCoordinates_one]

theorem kernelGenerator_order (n : ℕ) :
    orderOf (kernelGenerator n) = 4 * 5 ^ n := by
  rw [kernelGenerator, MulEquiv.orderOf_eq, ratioAt_order]

/-- The already proved maximal-order class number, transported to the actual Picard group. -/
theorem maximal_picard_card : Nat.card (CommRing.Pic (OK 71)) = 7 := by
  rw [← Nat.card_congr (ClassGroup.equivPic (OK 71)).toEquiv, K71.class_number_seven]

/-- The full Picard group of the actual conductor order has its expected
cardinality, derived from the proved kernel and actual base-change map. -/
theorem picard_card_totient (n : ℕ) :
    Nat.card (CommRing.Pic (order (5 ^ n))) = 7 * Nat.totient (5 ^ n) := by
  have h := Subgroup.card_ker_mul_card_of_surjective
    (K71ClassMap.pic_extend_five_power_surjective n)
  change Nat.card (CommRing.relPic (order (5 ^ n)) (OK 71)) *
    Nat.card (CommRing.Pic (OK 71)) = Nat.card (CommRing.Pic (order (5 ^ n))) at h
  rw [kernel_card_totient, maximal_picard_card] at h
  simpa [mul_comm] using h.symm

/-- The class number of the actual nonmaximal quadratic order at every level. -/
theorem class_number_totient (n : ℕ) :
    Nat.card (ClassGroup (order (5 ^ n))) = 7 * Nat.totient (5 ^ n) := by
  rw [Nat.card_congr (ClassGroup.equivPic (order (5 ^ n))).toEquiv, picard_card_totient]

/-- At conductor `5^(n+1)`, the actual ring-class number is `28*5^n`. -/
theorem class_number (n : ℕ) :
    Nat.card (ClassGroup (order (5 ^ (n + 1)))) = 28 * 5 ^ n := by
  rw [class_number_totient, Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5)]
  norm_num
  ring

/-- The actual conductor-25 ring-class group has 140 elements. -/
theorem class_number_25 : Nat.card (ClassGroup (order 25)) = 140 := by
  simpa using class_number 1

theorem kernel_cyclic (n : ℕ) :
    IsCyclic (CommRing.relPic (order (5 ^ (n + 1))) (OK 71)) :=
  (cyclicKernelCoordinates n).isCyclic.mp inferInstance

/-- Cyclicity of the actual Picard group follows from the cyclic kernel and
quotient of coprime orders; no candidate generator is assumed. -/
theorem picard_cyclic (n : ℕ) : IsCyclic (CommRing.Pic (order (5 ^ (n + 1)))) := by
  let : IsCyclic (CommRing.Pic (OK 71)) :=
    (ClassGroup.equivPic (OK 71)).isCyclic.mp K71.class_group_cyclic
  let : IsCyclic (CommRing.Pic.mapAlgebra (order (5 ^ (n + 1))) (OK 71)).ker :=
    kernel_cyclic n
  apply Group.isCyclic_of_coprime_card_ker
    (CommRing.Pic.mapAlgebra (order (5 ^ (n + 1))) (OK 71))
  · change Nat.Coprime (Nat.card (CommRing.relPic (order (5 ^ (n + 1))) (OK 71)))
      (Nat.card (CommRing.Pic (OK 71)))
    rw [kernel_card, maximal_picard_card]
    exact (by decide : Nat.Coprime 4 7).mul_left
      ((by decide : Nat.Coprime 5 7).pow_left n)
  · exact K71ClassMap.pic_extend_five_power_surjective (n + 1)

/-- The actual ring-class group is cyclic at every positive conductor level. -/
theorem class_group_cyclic (n : ℕ) : IsCyclic (ClassGroup (order (5 ^ (n + 1)))) :=
  (ClassGroup.equivPic (order (5 ^ (n + 1)))).isCyclic.mpr (picard_cyclic n)

end

end Exp7.K71RingClass
