import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Actual quotients of the complex plane by lattices

The quotient is the additive topological group `ℂ / L` itself. A discrete
full lattice gives a compact Hausdorff group. An inclusion of lattices
induces a continuous surjection whose kernel is the actual quotient of
the larger lattice by the smaller one.

This file does not assert algebraic elliptic-curve uniformization or an
algebraic isogeny theorem.
-/

namespace Exp7.CM

/-- The actual additive quotient of the complex plane by a `ℤ`-submodule. -/
abbrev Torus (L : Submodule ℤ ℂ) := ℂ ⧸ L

namespace Torus

variable {L L' L'' : Submodule ℤ ℂ}

/-- The projection from the complex plane to its lattice quotient. -/
def mk (L : Submodule ℤ ℂ) : ℂ →+ Torus L :=
  QuotientAddGroup.mk' L.toAddSubgroup

theorem mk_surjective (L : Submodule ℤ ℂ) : Function.Surjective (mk L) :=
  QuotientAddGroup.mk'_surjective _

@[simp] theorem mk_eq_zero (L : Submodule ℤ ℂ) (z : ℂ) : mk L z = 0 ↔ z ∈ L :=
  QuotientAddGroup.eq_zero_iff z

theorem continuous_mk (L : Submodule ℤ ℂ) : Continuous (mk L) :=
  QuotientAddGroup.continuous_mk

instance t2Space (L : Submodule ℤ ℂ) [DiscreteTopology L] : T2Space (Torus L) := by
  let : IsClosed (L.toAddSubgroup : Set ℂ) :=
    @AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ L.toAddSubgroup
      (inferInstanceAs (DiscreteTopology L))
  infer_instance

instance compactSpace (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (Torus L) := by
  apply isCompact_univ_iff.mp
  rw [← Set.range_eq_univ.mpr (mk_surjective L)]
  apply IsZLattice.isCompact_range_of_periodic L (mk L) (continuous_mk L)
  intro z w hw
  rw [map_add, (mk_eq_zero L w).mpr hw, add_zero]

/-- Inclusion of lattices induces the identity-on-representatives quotient map. -/
def map (h : L' ≤ L) : Torus L' →+ Torus L :=
  QuotientAddGroup.map L'.toAddSubgroup L.toAddSubgroup (AddMonoidHom.id ℂ) h

@[simp] theorem map_mk (h : L' ≤ L) (z : ℂ) : map h (mk L' z) = mk L z := rfl

theorem map_surjective (h : L' ≤ L) : Function.Surjective (map h) := by
  intro z
  obtain ⟨w, rfl⟩ := mk_surjective L z
  exact ⟨mk L' w, rfl⟩

theorem continuous_map (h : L' ≤ L) : Continuous (map h) := by
  apply (QuotientAddGroup.isQuotientMap_mk L'.toAddSubgroup).continuous_iff.mpr
  exact continuous_mk L

@[simp] theorem map_self (z : Torus L) : map (le_refl L) z = z := by
  obtain ⟨w, rfl⟩ := mk_surjective L z
  rfl

@[simp] theorem map_comp (h : L' ≤ L) (h' : L'' ≤ L') :
    (map h).comp (map h') = map (h'.trans h) := by
  ext z
  obtain ⟨w, rfl⟩ := mk_surjective L'' z
  rfl

/-- The larger lattice maps onto the kernel of the induced quotient map. -/
def kernelProjection (h : L' ≤ L) : L →+ (map h).ker where
  toFun z := ⟨mk L' z, (mk_eq_zero L z).mpr z.property⟩
  map_zero' := by ext; exact map_zero (mk L')
  map_add' x y := by ext; exact map_add (mk L') (x : ℂ) (y : ℂ)

@[simp] theorem kernelProjection_val (h : L' ≤ L) (z : L) :
    (kernelProjection h z : Torus L') = mk L' z := rfl

theorem kernelProjection_surjective (h : L' ≤ L) :
    Function.Surjective (kernelProjection h) := by
  intro z
  obtain ⟨w, hw⟩ := mk_surjective L' z.val
  have hm : w ∈ L := by
    apply (mk_eq_zero L w).mp
    rw [← map_mk h, hw]
    exact z.property
  exact ⟨⟨w, hm⟩, Subtype.ext hw⟩

theorem kernelProjection_ker (h : L' ≤ L) :
    (kernelProjection h).ker = (L'.comap L.subtype).toAddSubgroup := by
  ext z
  change kernelProjection h z = 0 ↔ (z : ℂ) ∈ L'
  rw [Subtype.ext_iff]
  exact mk_eq_zero L' z

/-- The kernel is exactly the larger lattice modulo the smaller lattice. -/
noncomputable def kernelEquiv (h : L' ≤ L) :
    (L ⧸ L'.comap L.subtype) ≃+ (map h).ker :=
  QuotientAddGroup.liftEquiv _ (kernelProjection_surjective h)
    (kernelProjection_ker h).symm

@[simp] theorem kernelEquiv_apply_mk (h : L' ≤ L) (z : L) :
    kernelEquiv h (Submodule.Quotient.mk z) = kernelProjection h z := rfl

theorem kernel_card (h : L' ≤ L) :
    Nat.card (map h).ker = Nat.card (L ⧸ L'.comap L.subtype) :=
  Nat.card_congr (kernelEquiv h).symm.toEquiv

/-- A continuous linear lattice equivalence descends to the actual quotient groups. -/
def equivOfLinearEquiv (e : ℂ ≃ₗ[ℤ] ℂ) (he : Continuous e) (he' : Continuous e.symm)
    (h : L.map e.toLinearMap = L') : Torus L ≃ₜ+ Torus L' where
  toAddEquiv := (Submodule.Quotient.equiv L L' e h).toAddEquiv
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.mpr
    exact (continuous_mk L').comp he
  continuous_invFun := by
    apply (QuotientAddGroup.isQuotientMap_mk L'.toAddSubgroup).continuous_iff.mpr
    exact (continuous_mk L).comp he'

@[simp] theorem equivOfLinearEquiv_mk (e : ℂ ≃ₗ[ℤ] ℂ)
    (he : Continuous e) (he' : Continuous e.symm) (h : L.map e.toLinearMap = L') (z : ℂ) :
    equivOfLinearEquiv e he he' h (mk L z) = mk L' (e z) := rfl

/-- Complex-scalar homothety of actual lattices induces an actual quotient isomorphism. -/
def homothetyEquiv (a : ℂˣ) (h : L.map (LinearMap.mulLeft ℤ (a : ℂ)) = L') :
    Torus L ≃ₜ+ Torus L' :=
  equivOfLinearEquiv (a.mulLeftLinearEquiv ℤ ℂ)
    (continuous_const.mul continuous_id) (continuous_const.mul continuous_id) h

@[simp] theorem homothetyEquiv_mk (a : ℂˣ)
    (h : L.map (LinearMap.mulLeft ℤ (a : ℂ)) = L') (z : ℂ) :
    homothetyEquiv a h (mk L z) = mk L' ((a : ℂ) * z) := rfl

section Embedding

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

/-- The torus map associated with an embedded submodule of an arithmetic module. -/
def embeddedMap (e : M →ₗ[ℤ] ℂ) (J : Submodule ℤ M) :
    Torus (J.map e) →+ Torus e.range :=
  map LinearMap.map_le_range

@[simp] theorem embeddedMap_mk (e : M →ₗ[ℤ] ℂ) (J : Submodule ℤ M) (z : ℂ) :
    embeddedMap e J (mk (J.map e) z) = mk e.range z := rfl

/-- Arithmetic elements give the actual points in the kernel of an embedded map. -/
def embeddedKernelProjection (e : M →ₗ[ℤ] ℂ) (J : Submodule ℤ M) :
    M →+ (embeddedMap e J).ker :=
  (kernelProjection LinearMap.map_le_range).comp e.rangeRestrict.toAddMonoidHom

@[simp] theorem embeddedKernelProjection_val (e : M →ₗ[ℤ] ℂ)
    (J : Submodule ℤ M) (z : M) :
    (embeddedKernelProjection e J z : Torus (J.map e)) = mk (J.map e) (e z) := rfl

theorem embeddedKernelProjection_surjective (e : M →ₗ[ℤ] ℂ) (J : Submodule ℤ M) :
    Function.Surjective (embeddedKernelProjection e J) :=
  (kernelProjection_surjective _).comp e.surjective_rangeRestrict

theorem embeddedKernelProjection_ker (e : M →ₗ[ℤ] ℂ) (he : Function.Injective e)
    (J : Submodule ℤ M) : (embeddedKernelProjection e J).ker = J.toAddSubgroup := by
  ext z
  change embeddedKernelProjection e J z = 0 ↔ z ∈ J
  rw [Subtype.ext_iff]
  change mk (J.map e) (e z) = 0 ↔ z ∈ J
  rw [mk_eq_zero]
  exact SetLike.ext_iff.mp (Submodule.comap_map_eq_of_injective he J) z

/-- Embedding an arithmetic module preserves the exact kernel quotient. -/
noncomputable def embeddedKernelEquiv (e : M →ₗ[ℤ] ℂ) (he : Function.Injective e)
    (J : Submodule ℤ M) : (M ⧸ J) ≃+ (embeddedMap e J).ker :=
  QuotientAddGroup.liftEquiv _ (embeddedKernelProjection_surjective e J)
    (embeddedKernelProjection_ker e he J).symm

@[simp] theorem embeddedKernelEquiv_apply_mk (e : M →ₗ[ℤ] ℂ)
    (he : Function.Injective e) (J : Submodule ℤ M) (z : M) :
    embeddedKernelEquiv e he J (Submodule.Quotient.mk z) =
      embeddedKernelProjection e J z := rfl

theorem embeddedMap_kernel_card (e : M →ₗ[ℤ] ℂ) (he : Function.Injective e)
    (J : Submodule ℤ M) : Nat.card (embeddedMap e J).ker = Nat.card (M ⧸ J) :=
  Nat.card_congr (embeddedKernelEquiv e he J).symm.toEquiv

/-- Elements of the larger arithmetic submodule project onto the geometric kernel. -/
def mappedKernelProjection (e : M →ₗ[ℤ] ℂ) {P Q : Submodule ℤ M} (h : P ≤ Q) :
    Q →+ (map (Submodule.map_mono (f := e) h)).ker where
  toFun z := ⟨mk (P.map e) (e z), (mk_eq_zero (Q.map e) (e z)).mpr
    (Submodule.mem_map.mpr ⟨z, z.property, rfl⟩)⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem mappedKernelProjection_surjective (e : M →ₗ[ℤ] ℂ)
    {P Q : Submodule ℤ M} (h : P ≤ Q) :
    Function.Surjective (mappedKernelProjection e h) := by
  intro z
  obtain ⟨w, hw⟩ := mk_surjective (P.map e) z.val
  have hm : w ∈ Q.map e := by
    apply (mk_eq_zero (Q.map e) w).mp
    rw [← map_mk (Submodule.map_mono h), hw]
    exact z.property
  obtain ⟨x, hx, rfl⟩ := hm
  exact ⟨⟨x, hx⟩, Subtype.ext hw⟩

theorem mappedKernelProjection_ker (e : M →ₗ[ℤ] ℂ) (he : Function.Injective e)
    {P Q : Submodule ℤ M} (h : P ≤ Q) :
    (mappedKernelProjection e h).ker =
      P.toAddSubgroup.comap Q.toAddSubgroup.subtype := by
  ext z
  change mappedKernelProjection e h z = 0 ↔ (z : M) ∈ P
  rw [Subtype.ext_iff]
  change mk (P.map e) (e z) = 0 ↔ (z : M) ∈ P
  rw [mk_eq_zero]
  exact SetLike.ext_iff.mp (Submodule.comap_map_eq_of_injective he P) (z : M)

/-- Arithmetic submodule quotients identify the kernel of the actual image-lattice map. -/
noncomputable def mappedKernelEquiv (e : M →ₗ[ℤ] ℂ) (he : Function.Injective e)
    {P Q : Submodule ℤ M} (h : P ≤ Q) :
    (Q ⧸ P.toAddSubgroup.comap Q.toAddSubgroup.subtype) ≃+
      (map (Submodule.map_mono (f := e) h)).ker :=
  QuotientAddGroup.liftEquiv _ (mappedKernelProjection_surjective e h)
    (mappedKernelProjection_ker e he h).symm

theorem mappedMap_kernel_card (e : M →ₗ[ℤ] ℂ) (he : Function.Injective e)
    {P Q : Submodule ℤ M} (h : P ≤ Q) :
    Nat.card (map (Submodule.map_mono (f := e) h)).ker =
      Nat.card (Q ⧸ P.toAddSubgroup.comap Q.toAddSubgroup.subtype) :=
  Nat.card_congr (mappedKernelEquiv e he h).symm.toEquiv

end Embedding

end Torus

end Exp7.CM
