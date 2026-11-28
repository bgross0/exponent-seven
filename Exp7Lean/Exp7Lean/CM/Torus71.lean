import Exp7Lean.CM.Embedding71
import Exp7Lean.CM.Lattice71
import Exp7Lean.CM.Torus

/-!
# The actual norm-two map of complex-lattice quotients

The embedded ideal `(2,f*omega)` is contained in the embedded order
`Z + f*OK71`. The identity of the complex plane therefore descends to a
continuous surjective homomorphism between their actual quotient groups.
Its kernel is identified with the actual residue field `ZMod 2`.

For nonzero conductors both quotients are compact Hausdorff groups. The
proof does not assume or assert algebraic elliptic-curve uniformization.
-/

namespace Exp7.K71Complex

open K71Order K71ClassMap K71NormTwo CM

noncomputable section

/-- The actual complex quotient belonging to the conductor order. -/
abbrev orderTorus (f : ℕ) := Torus (orderLattice f)

/-- The actual complex quotient belonging to the named ideal above two. -/
abbrev idealTorus (f : ℕ) := Torus (idealLattice f)

/-- The map induced by inclusion of the actual norm-two ideal in its order. -/
def normTwoMap (f : ℕ) : idealTorus f →+ orderTorus f :=
  Torus.embeddedMap (orderEmbedding f).toLinearMap ((idealTwo f).restrictScalars ℤ)

@[simp] theorem normTwoMap_mk (f : ℕ) (z : ℂ) :
    normTwoMap f (Torus.mk (idealLattice f) z) = Torus.mk (orderLattice f) z := rfl

theorem normTwoMap_surjective (f : ℕ) : Function.Surjective (normTwoMap f) :=
  Torus.map_surjective (idealLattice_le_orderLattice f)

theorem normTwoMap_continuous (f : ℕ) : Continuous (normTwoMap f) :=
  Torus.continuous_map (idealLattice_le_orderLattice f)

/-- The kernel is the genuine arithmetic quotient by the actual norm-two ideal. -/
def normTwoKernelEquiv (f : ℕ) :
    ((order f) ⧸ idealTwo f) ≃+ (normTwoMap f).ker :=
  Torus.embeddedKernelEquiv (orderEmbedding f).toLinearMap
    (orderEmbedding_injective f) ((idealTwo f).restrictScalars ℤ)

/-- The norm-two torus map has its actual kernel identified with the two-element field. -/
def normTwoKernelEquivZModTwo (f : ℕ) : (normTwoMap f).ker ≃+ ZMod 2 :=
  (normTwoKernelEquiv f).symm.trans (quotientEquivZModTwo f).toAddEquiv

theorem normTwoMap_kernel_card (f : ℕ) : Nat.card (normTwoMap f).ker = 2 := by
  rw [Nat.card_congr (normTwoKernelEquivZModTwo f).toEquiv, Nat.card_zmod]

/-- Every fiber of the actual map has exactly two points. -/
theorem normTwoMap_fiber_card (f : ℕ) (z : orderTorus f) :
    Nat.card ((normTwoMap f) ⁻¹' {z}) = 2 := by
  rw [Nat.card_congr
    (AddMonoidHom.fiberEquivKerOfSurjective (normTwoMap_surjective f) z),
    normTwoMap_kernel_card]

/-- The nontrivial kernel point is represented by the complex number one. -/
def normTwoKernelPoint (f : ℕ) : (normTwoMap f).ker :=
  normTwoKernelEquiv f (Ideal.Quotient.mk (idealTwo f) 1)

@[simp] theorem normTwoKernelPoint_val (f : ℕ) :
    (normTwoKernelPoint f : idealTorus f) = Torus.mk (idealLattice f) 1 := by
  change Torus.mk (idealLattice f) (orderEmbedding f 1) = _
  rw [map_one]

@[simp] theorem normTwoKernelPoint_residue (f : ℕ) :
    normTwoKernelEquivZModTwo f (normTwoKernelPoint f) = 1 := by
  simp [normTwoKernelEquivZModTwo, normTwoKernelPoint]

theorem normTwoKernelPoint_ne_zero (f : ℕ) : normTwoKernelPoint f ≠ 0 := by
  intro h
  have := congrArg (normTwoKernelEquivZModTwo f) h
  simp only [normTwoKernelPoint_residue, map_zero, one_ne_zero] at this

/-- The compactness assertion applies to the literal order quotient. -/
theorem orderTorus_compact (f : ℕ) [NeZero f] : CompactSpace (orderTorus f) :=
  inferInstance

/-- The compactness assertion applies to the literal ideal quotient. -/
theorem idealTorus_compact (f : ℕ) [NeZero f] : CompactSpace (idealTorus f) :=
  inferInstance

theorem orderTorus_hausdorff (f : ℕ) [NeZero f] : T2Space (orderTorus f) :=
  inferInstance

theorem idealTorus_hausdorff (f : ℕ) [NeZero f] : T2Space (idealTorus f) :=
  inferInstance

end

end Exp7.K71Complex

namespace Exp7.K71Torus

open K71Order K71ClassMap K71Complex CM
open scoped nonZeroDivisors

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

private abbrev K := FractionRing (OK 71)

/-- The actual complex quotient attached to an arbitrary fractional ideal. -/
abbrev ofIdeal (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :=
  Torus (K71Lattice.idealLattice f I)

/-- The actual result of multiplication by the named norm-two ideal. -/
def stepIdeal (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    FractionalIdeal (order f)⁰ K :=
  (idealTwo f : FractionalIdeal (order f)⁰ K) * I

theorem stepIdeal_le (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    (stepIdeal f I : Submodule (order f) K) ≤ (I : Submodule (order f) K) := by
  change ((idealTwo f : FractionalIdeal (order f)⁰ K) : Submodule (order f) K) *
    (I : Submodule (order f) K) ≤ (I : Submodule (order f) K)
  exact CMIdealAction.integralIdeal_mul_le (idealTwo f) (I : Submodule (order f) K)

theorem stepLattice_le (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    K71Lattice.idealLattice f (stepIdeal f I) ≤ K71Lattice.idealLattice f I :=
  Submodule.map_mono (show
    ((stepIdeal f I : Submodule (order f) K).restrictScalars ℤ) ≤
      ((I : Submodule (order f) K).restrictScalars ℤ) from stepIdeal_le f I)

/-- The actual map `ℂ / (J_f I) → ℂ / I`, induced by the identity of `ℂ`. -/
def normTwoStepMap (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    ofIdeal f (stepIdeal f I) →+ ofIdeal f I :=
  Torus.map (stepLattice_le f I)

@[simp] theorem normTwoStepMap_mk (f : ℕ) (I : FractionalIdeal (order f)⁰ K) (z : ℂ) :
    normTwoStepMap f I (Torus.mk (K71Lattice.idealLattice f (stepIdeal f I)) z) =
      Torus.mk (K71Lattice.idealLattice f I) z := rfl

theorem normTwoStepMap_surjective (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    Function.Surjective (normTwoStepMap f I) :=
  Torus.map_surjective (stepLattice_le f I)

theorem normTwoStepMap_continuous (f : ℕ) (I : FractionalIdeal (order f)⁰ K) :
    Continuous (normTwoStepMap f I) :=
  Torus.continuous_map (stepLattice_le f I)

/-- At every actual invertible ideal the norm-two step has kernel cardinality two. -/
theorem normTwoStepMap_kernel_card (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) : Nat.card (normTwoStepMap f U.val).ker = 2 := by
  let := order_isFractionRing (NeZero.ne f)
  have hstep : ((stepIdeal f U.val : Submodule (order f) K).restrictScalars ℤ) ≤
      ((U.val : Submodule (order f) K).restrictScalars ℤ) := stepIdeal_le f U.val
  change Nat.card (Torus.map
    (Submodule.map_mono (f := K71Lattice.fieldLinear) hstep)).ker = 2
  rw [Torus.mappedMap_kernel_card _ fieldEmbedding_injective hstep]
  exact CMIdealAction.normTwo_submodule_step_card f
    (FractionalIdeal.unitsMulEquivSubmodule U)

/-- Every fiber has two points for every invertible ideal representative. -/
theorem normTwoStepMap_fiber_card (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) (z : ofIdeal f U.val) :
    Nat.card ((normTwoStepMap f U.val) ⁻¹' {z}) = 2 := by
  rw [Nat.card_congr
    (AddMonoidHom.fiberEquivKerOfSurjective (normTwoStepMap_surjective f U.val) z),
    normTwoStepMap_kernel_card]

theorem stepIdeal_ne_zero (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) : stepIdeal f U.val ≠ 0 := by
  let := order_isFractionRing (NeZero.ne f)
  intro h
  have hz : (idealTwo f : FractionalIdeal (order f)⁰ K) = 0 := by
    have hm := congrArg (fun J : FractionalIdeal (order f)⁰ K => J * (U⁻¹).val) h
    simpa [stepIdeal, mul_assoc] using hm
  have hj : idealTwo f = ⊥ := FractionalIdeal.coeIdeal_eq_zero.mp hz
  have ht : (2 : order f) ∈ idealTwo f := Ideal.subset_span (by simp)
  rw [hj] at ht
  norm_num at ht

theorem ofUnitIdeal_compact (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) : CompactSpace (ofIdeal f U.val) :=
  inferInstance

theorem ofStepIdeal_compact (f : ℕ) [NeZero f]
    (U : (FractionalIdeal (order f)⁰ K)ˣ) : CompactSpace (ofIdeal f (stepIdeal f U.val)) := by
  let := K71Lattice.idealLattice_full f _ (stepIdeal_ne_zero f U)
  infer_instance

theorem ofIdeal_hausdorff (f : ℕ) [NeZero f]
    (I : FractionalIdeal (order f)⁰ K) : T2Space (ofIdeal f I) :=
  inferInstance

end

end Exp7.K71Torus
