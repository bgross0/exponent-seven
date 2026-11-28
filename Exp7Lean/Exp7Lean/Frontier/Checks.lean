import Exp7Lean.Frontier.All

/-! Check the exact height-60 coefficient and the proof dependencies of every
exported frontier theorem. This includes the undamped identity for the actual row transform. -/

namespace Exp7.Frontier

example : (((60 + 1 : ℝ) ^ 2 + 60 ^ 2) / 60 ^ 4) = 7321 / 12960000 := by
  norm_num

example : realZeroKernel 61 (1 / 2 + 60 * Complex.I) = 242 / 29041 := by
  norm_num [realZeroKernel]

example : 1 / (60 : ℝ) ^ 4 ≤ (7321 / 12960000) / (61 ^ 2 + 60 ^ 2) := by
  norm_num

#print axioms pointwise_identity_unconditional
#print axioms re_one_div_sub_eq_offLine
#print axioms summable_offLineZerosKernel
#print axioms offLineZerosKernel_eq_of_GRH
#print axioms offLine_poisson_bound
#print axioms integral_h_mul_offLineZerosKernel
#print axioms offLineZeroSideR_eq_arithSideR_of_half_lt
#print axioms re_one_div_real_sub
#print axioms summable_realZeroKernel
#print axioms realZeroKernel_tsum
#print axioms logDerivativeMass_eq
#print axioms realZeroKernel_nonneg
#print axioms standard_weight_le_kernel
#print axioms standard_mass_le
#print axioms shifted_weight_le_kernel
#print axioms summable_shifted_weight
#print axioms shifted_mass_le
#print axioms quartic_tail_weight
#print axioms high_zero_loss_le
#print axioms zero_sum_lower_bound
#print axioms mult_reflection
#print axioms exists_right_zero_of_not_lowStrip
#print axioms exists_right_zero_of_margin
#print axioms zero_obstruction_of_inert_certificate
#print axioms zeroRows_cutoff
#print axioms zeroRows_cover
#print axioms exists_inert_zeroRow

#print axioms expTwist_convolution
#print axioms complexTransform_convolution
#print axioms expTwist_intervalBox
#print axioms integrable_expTwist_intervalBox
#print axioms complexTransform_intervalBox
#print axioms complexTransform_intervalBox_zero
#print axioms expTwist_haarBase
#print axioms expTwist_averagingBox
#print axioms integrable_expTwist_haarBase
#print axioms integrable_expTwist_averagingBox
#print axioms integrable_expTwist_smoothedHaar
#print axioms complexTransform_smoothedHaar_factor
#print axioms complexTransform_haarBase
#print axioms complexTransform_averagingBox
#print axioms complexTransform_smoothedHaar
#print axioms complexTransform_smoothedHaar_zero
#print axioms complexSinc_zero
#print axioms complexSinc_of_ne_zero
#print axioms analyticAt_complexSinc
#print axioms complexSinc_neg
#print axioms complexSinc_ofReal
#print axioms smoothG_zero
#print axioms smoothH_zero
#print axioms analyticAt_smoothG
#print axioms analyticAt_smoothH
#print axioms smoothG_neg
#print axioms smoothH_product
#print axioms smoothG_closed
#print axioms complexTransform_smoothedHaar_eq_smoothG
#print axioms smoothH_closed
#print axioms smoothH_ofReal
#print axioms smoothH_real_nonneg
#print axioms smoothH_real_im
#print axioms expTwist_reflect
#print axioms complexTransform_reflect
#print axioms integrable_expTwist_smoothCorrelation
#print axioms complexTransform_smoothCorrelation
#print axioms norm_cos_le_cosh_im
#print axioms norm_sin_le_cosh_im
#print axioms smoothTailConstant_nonneg
#print axioms cosh_mul_im_le
#print axioms smoothH_strip_bound
#print axioms smoothH_quartic_bound
#print axioms zeroFrequency_parts
#print axioms smoothH_zero_quartic_bound
#print axioms smoothH_high_zero_loss_le
#print axioms smoothH_strip_weight_bound
#print axioms summable_smoothH_zero_norm
#print axioms summable_smoothH_zero
#print axioms summable_smoothH_zero_re
#print axioms smoothH_zero_sum_lower_bound
#print axioms smoothH_zero_obstruction_of_inert_certificate

#print axioms intervalBox_product_ae
#print axioms integrable_intervalBox_product
#print axioms intervalBox_convolution
#print axioms smoothedHaar_eq_ofReal
#print axioms continuous_smoothedHaarReal
#print axioms continuous_smoothedHaar
#print axioms smoothedHaar_im
#print axioms intervalOverlap_zero_left
#print axioms intervalOverlap_zero_right
#print axioms intervalOverlap_reflect
#print axioms smoothedHaarReal_neg
#print axioms smoothedHaarReal_zero_of_abs_ge
#print axioms hasCompactSupport_smoothedHaarReal
#print axioms smoothedHaarReal_central
#print axioms smoothedHaarReal_plateau
#print axioms smoothedHaarReal_outer
#print axioms smoothedHaarReal_sq_central_integral
#print axioms smoothedHaarReal_sq_plateau_integral
#print axioms smoothedHaarReal_sq_outer_integral
#print axioms smoothedHaarReal_sq_positive_integral
#print axioms smoothedHaarReal_sq_integral
#print axioms smoothedHaar_norm_sq_integral
#print axioms smoothCorrelation_eq_ofReal
#print axioms smoothCorrelation_im
#print axioms smoothCorrelation_zero
#print axioms integrable_smoothedHaarReal
#print axioms hasCompactSupport_smoothedHaar
#print axioms continuous_smoothCorrelation
#print axioms smoothCorrelation_zero_of_abs_ge
#print axioms hasCompactSupport_smoothCorrelation
#print axioms integrable_smoothCorrelation
#print axioms smoothCorrelation_neg
#print axioms continuous_smoothSpectrum
#print axioms smoothH_real_decay
#print axioms integrable_smoothH_real
#print axioms fourier_smoothCorrelation
#print axioms smoothCorrelation_fourier_inverse
#print axioms smoothCorrelation_cosine_inverse
#print axioms weilAdmissible_smoothCorrelation
#print axioms smoothSpectrum_integral
#print axioms smoothCorrelation_abs_le_one
#print axioms weilAdmissible_smoothCorrelation_row
#print axioms smoothed_row_damped_formula

#print axioms smoothCorrelation_row_eq_truncatedCubic
#print axioms rowTruncatedCubic_eq_piece
#print axioms rowCubicPieces_cover
#print axioms rowTruncatedCubic_zero_of_one_le
#print axioms smoothCorrelation_row_eq_piece

#print axioms rowTruncatedCubic_deficit_le
#print axioms smoothCorrelation_row_deficit
#print axioms aKer_mul_le_arch_majorant
#print axioms smoothCorrelation_row_arch_estimate
#print axioms row_height60_zero_obstruction

#print axioms smoothH_low_strip
#print axioms smoothH_row_low_zero
#print axioms zeroRow_height60_obstruction

#print axioms differentiable_cosineLaplace
#print axioms contDiff_rowCorrelation
#print axioms cosineLaplace_weight_bound
#print axioms poisson_pair_eq_cosine_integral
#print axioms cosineLaplace_ofReal
#print axioms differentiable_continuedZeroSide
#print axioms smoothed_row_undamped_formula
#print axioms zeroRow_height60_of_margin

#print axioms re_logDerivative_le
#print axioms conductorMass_two_le
#print axioms conductorMass_sixtyOne_le
#print axioms zeroRow_height60_of_prime_sum
#print axioms requiredPrimeSum_bounds
#print axioms primeChunk_split
#print axioms primeChunk_join
#print axioms inertSum_ge_of_primeChunk
#print axioms primeTotal19000
#print axioms primeTotal30000
#print axioms primeTotal100000
#print axioms primeTotal1000000Part0
#print axioms primeTotal1000000Part1
#print axioms primeTotal1000000Part2
#print axioms primeTotal1000000Part3
#print axioms primeTotal1000000Part4
#print axioms primeTotal1000000Part5
#print axioms primeTotal1000000Part6
#print axioms primeTotal1000000Part7
#print axioms primeTotal1000000
#print axioms inertSum_four_rows
#print axioms exp7_forces_height60_zero
#print axioms fundamental_exp7_forces_height60_zero

end Exp7.Frontier
