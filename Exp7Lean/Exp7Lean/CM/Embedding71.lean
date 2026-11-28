import Exp7Lean.RingClass.NormTwoIndex71
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Actual complex lattices for the orders of discriminant -71

The selected embedding sends omega to `(1 + i*sqrt(71))/2`, in the upper
half plane. The images of the actual conductor order and its norm-two
ideal are proved equal to their explicit period lattices. These are
discrete full lattices in the actual complex plane.
-/

namespace Exp7.K71Complex

open QuadraticAlgebra K71Order K71ClassMap

noncomputable section

local instance : Fact (Nat.Prime 71) := ⟨by norm_num⟩
local instance : Fact (71 % 4 = 3) := ⟨by norm_num⟩

/-- The chosen complex root with positive imaginary part. -/
def omegaComplex : ℂ := ⟨1 / 2, Real.sqrt 71 / 2⟩

@[simp] theorem omegaComplex_re : omegaComplex.re = 1 / 2 := rfl
@[simp] theorem omegaComplex_im : omegaComplex.im = Real.sqrt 71 / 2 := rfl

theorem omegaComplex_im_pos : 0 < omegaComplex.im := by
  rw [omegaComplex_im]
  positivity

theorem omegaComplex_relation : omegaComplex ^ 2 = omegaComplex - 18 := by
  have hs : Real.sqrt 71 ^ 2 = 71 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [omegaComplex, pow_two] <;> nlinarith

/-- The actual embedding of the maximal quadratic order into the complex plane. -/
def embedding : OK 71 →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨omegaComplex, by
    norm_num [aOf, zsmul_eq_mul]
    linear_combination omegaComplex_relation⟩

@[simp] theorem embedding_omega : embedding ω = omegaComplex := by
  simp [embedding, QuadraticAlgebra.lift_apply_apply]

theorem embedding_apply (z : OK 71) :
    embedding z = (z.re : ℂ) + z.im * omegaComplex := by
  calc
    embedding z = embedding (z.re • 1 + z.im • ω) :=
      congrArg embedding (re_smul_add_im_smul z).symm
    _ = _ := by simp [zsmul_eq_mul]

theorem embedding_injective : Function.Injective embedding := by
  intro z w h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  rw [embedding_apply, embedding_apply] at hi hr
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im,
    Complex.intCast_re, zero_add, zero_mul, add_zero] at hi
  have him : z.im = w.im := by
    have : (z.im : ℝ) = w.im := mul_right_cancel₀ (ne_of_gt omegaComplex_im_pos) hi
    exact_mod_cast this
  have hre : z.re = w.re := by
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_im, zero_mul, sub_zero] at hr
    rw [him] at hr
    exact_mod_cast add_right_cancel hr
  exact QuadraticAlgebra.ext hre him

/-- The same selected embedding extended to the actual fraction field. -/
def fieldEmbedding : FractionRing (OK 71) →+* ℂ :=
  IsFractionRing.lift embedding_injective

@[simp] theorem fieldEmbedding_algebraMap (z : OK 71) :
    fieldEmbedding (algebraMap (OK 71) (FractionRing (OK 71)) z) = embedding z :=
  IsFractionRing.lift_algebraMap embedding_injective z

theorem fieldEmbedding_injective : Function.Injective fieldEmbedding :=
  fieldEmbedding.injective

/-- The actual conductor-order embedding, with its scalar ring fixed to the integers. -/
def orderEmbedding (f : ℕ) : order f →ₐ[ℤ] ℂ :=
  embedding.comp (order f).subtype.toIntAlgHom

@[simp] theorem orderEmbedding_apply (f : ℕ) (z : order f) :
    orderEmbedding f z = embedding z.val := rfl

theorem orderEmbedding_injective (f : ℕ) : Function.Injective (orderEmbedding f) :=
  embedding_injective.comp Subtype.val_injective

theorem period_independent {f : ℕ} (hf : f ≠ 0) {a : ℝ} (ha : a ≠ 0) :
    LinearIndependent ℝ ![(a : ℂ), (f : ℂ) * omegaComplex] := by
  rw [LinearIndependent.pair_iff]
  intro x y h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im,
    Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul,
    zero_add, add_zero, mul_zero, smul_eq_mul, Complex.zero_im] at hi
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf
  have hy : y = 0 := (mul_eq_zero.mp hi).resolve_right
    (mul_ne_zero hf' (ne_of_gt omegaComplex_im_pos))
  have hr := congrArg Complex.re h
  simp only [hy, zero_smul, add_zero, Complex.smul_re, Complex.ofReal_re,
    smul_eq_mul, Complex.zero_re] at hr
  exact ⟨(mul_eq_zero.mp hr).resolve_right ha, hy⟩

/-- The complex period pair of the actual positive conductor order. -/
def orderPeriods (f : ℕ) (hf : f ≠ 0) : PeriodPair where
  ω₁ := 1
  ω₂ := (f : ℂ) * omegaComplex
  indep := period_independent hf (by norm_num : (1 : ℝ) ≠ 0)

/-- The complex period pair of the actual ideal above two. -/
def idealPeriods (f : ℕ) (hf : f ≠ 0) : PeriodPair where
  ω₁ := 2
  ω₂ := (f : ℂ) * omegaComplex
  indep := period_independent hf (by norm_num : (2 : ℝ) ≠ 0)

/-- The literal complex image of the actual conductor order. -/
def orderLattice (f : ℕ) : Submodule ℤ ℂ := (orderEmbedding f).toLinearMap.range

theorem mem_orderLattice (f : ℕ) (z : ℂ) :
    z ∈ orderLattice f ↔ ∃ a b : ℤ, (a : ℂ) + b * ((f : ℂ) * omegaComplex) = z := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨b, hb⟩ := x.property
    refine ⟨x.val.re, b, ?_⟩
    change (x.val.re : ℂ) + b * ((f : ℂ) * omegaComplex) = orderEmbedding f x
    rw [orderEmbedding_apply, embedding_apply, hb]
    push_cast
    ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨(a : OK 71) + (b : OK 71) * ((f : OK 71) * ω), ?_⟩, ?_⟩
    · simp [mem_order_iff]
    · simp [orderEmbedding, embedding_omega]

theorem orderLattice_eq_periods (f : ℕ) (hf : f ≠ 0) :
    orderLattice f = (orderPeriods f hf).lattice := by
  ext z
  rw [mem_orderLattice, PeriodPair.mem_lattice]
  simp [orderPeriods]

instance orderLattice_discrete (f : ℕ) [NeZero f] : DiscreteTopology (orderLattice f) := by
  rw [orderLattice_eq_periods f (NeZero.ne f)]
  infer_instance

instance orderLattice_full (f : ℕ) [NeZero f] : IsZLattice ℝ (orderLattice f) := by
  refine ⟨?_⟩
  rw [orderLattice_eq_periods f (NeZero.ne f)]
  exact IsZLattice.span_top

/-- The literal complex image of the actual integral norm-two ideal. -/
def idealLattice (f : ℕ) : Submodule ℤ ℂ :=
  ((idealTwo f).restrictScalars ℤ).map (orderEmbedding f).toLinearMap

theorem mem_idealLattice (f : ℕ) (z : ℂ) :
    z ∈ idealLattice f ↔
      ∃ a b : ℤ, (a : ℂ) * 2 + b * ((f : ℂ) * omegaComplex) = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hr : (2 : ℤ) ∣ x.val.re := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      change x ∈ RingHom.ker (K71NormTwo.residueTwo f)
      rw [K71NormTwo.residueTwo_ker]
      exact hx
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := x.property
    refine ⟨a, b, ?_⟩
    change (a : ℂ) * 2 + b * ((f : ℂ) * omegaComplex) = orderEmbedding f x
    rw [orderEmbedding_apply, embedding_apply, ha, hb]
    push_cast
    ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨(a : order f) * 2 + (b : order f) * beta f, ?_, ?_⟩
    · exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · change orderEmbedding f ((a : order f) * 2 + (b : order f) * beta f) = _
      have hbeta : orderEmbedding f (beta f) = (f : ℂ) * omegaComplex := by
        change embedding ((f : OK 71) * ω) = _
        simp
      simp only [map_add, map_mul, map_intCast, map_ofNat, hbeta]

theorem idealLattice_eq_periods (f : ℕ) (hf : f ≠ 0) :
    idealLattice f = (idealPeriods f hf).lattice := by
  ext z
  rw [mem_idealLattice, PeriodPair.mem_lattice]
  rfl

theorem idealLattice_le_orderLattice (f : ℕ) : idealLattice f ≤ orderLattice f := by
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, rfl⟩

instance idealLattice_discrete (f : ℕ) [NeZero f] : DiscreteTopology (idealLattice f) := by
  rw [idealLattice_eq_periods f (NeZero.ne f)]
  infer_instance

instance idealLattice_full (f : ℕ) [NeZero f] : IsZLattice ℝ (idealLattice f) := by
  refine ⟨?_⟩
  rw [idealLattice_eq_periods f (NeZero.ne f)]
  exact IsZLattice.span_top

/-- The order and its literal complex image are the same integer module. -/
def orderEquivLattice (f : ℕ) : order f ≃ₗ[ℤ] orderLattice f :=
  LinearEquiv.ofInjective (orderEmbedding f).toLinearMap (orderEmbedding_injective f)

/-- The norm-two ideal and its literal complex image are the same integer module. -/
def idealEquivLattice (f : ℕ) : idealTwo f ≃ₗ[ℤ] idealLattice f :=
  Submodule.equivMapOfInjective (orderEmbedding f).toLinearMap
    (orderEmbedding_injective f) ((idealTwo f).restrictScalars ℤ)

end

end Exp7.K71Complex
