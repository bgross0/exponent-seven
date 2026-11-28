import Exp7Lean.RingClass.Tower71
import Exp7Lean.RingClass.NormTwoIndex71
import Exp7Lean.RingClass.Kernel71

/-! Axiom and signature inventory for the actual ring-class arithmetic. -/

#print axioms Exp7.K71Order.mem_order_iff
#print axioms Exp7.K71Order.mem_order_iff_exists
#print axioms Exp7.K71Order.intCast_mem_order
#print axioms Exp7.K71Order.mul_mem_order
#print axioms Exp7.K71Order.order_one
#print axioms Exp7.K71Order.order_le_iff_dvd
#print axioms Exp7.K71Order.order_pow_succ_le
#print axioms Exp7.K71Order.order_ne_top
#print axioms Exp7.K71Order.imMod_surjective
#print axioms Exp7.K71Order.imMod_ker
#print axioms Exp7.K71Order.order_index
#print axioms Exp7.K71Order.mem_conductorIdeal_iff
#print axioms Exp7.K71Order.conductorIdeal_subset_order
#print axioms Exp7.K71Order.ideal_le_conductorIdeal_iff
#print axioms Exp7.K71Order.mem_span_conductor_iff
#print axioms Exp7.K71Order.conductorIdeal_eq_span
#print axioms Exp7.K71Order.realMod_surjective
#print axioms Exp7.K71Order.realMod_ker
#print axioms Exp7.K71Order.conductorQuotient_card
#print axioms Exp7.K71Order.algebraMap_order_apply
#print axioms Exp7.K71Order.modelMap_re
#print axioms Exp7.K71Order.modelMap_im
#print axioms Exp7.K71Order.modelMap_injective
#print axioms Exp7.K71Order.modelMap_range
#print axioms Exp7.K71Order.model_discriminant
#print axioms Exp7.K71Order.algebraMap_fraction_apply
#print axioms Exp7.K71Order.order_isFractionRing
#print axioms Exp7.K71Five.units_card
#print axioms Exp7.K71Five.fourth_power_order_of_reduce25
#print axioms Exp7.K71Five.order_of_reduce25
#print axioms Exp7.K71Five.generates_of_reduce25
#print axioms Exp7.K71Five.existsUnique_omega
#print axioms Exp7.K71Five.omegaFive_relation
#print axioms Exp7.K71Five.omegaFive_congr
#print axioms Exp7.K71Five.omegaResidue_relation
#print axioms Exp7.K71Five.omegaResidue_discriminant
#print axioms Exp7.K71Five.rootDifference_isUnit
#print axioms Exp7.K71Five.omegaResidue_compatible
#print axioms Exp7.K71Five.omegaResidue_one
#print axioms Exp7.K71Five.omegaResidue_two
#print axioms Exp7.K71Five.splitPadic_omega
#print axioms Exp7.K71Five.splitResidue_omega
#print axioms Exp7.K71Five.splitResidue_compatible
#print axioms Exp7.K71Five.splitResidue_two
#print axioms Exp7.K71Five.principal_images_units
#print axioms Exp7.K71Five.coe_alphaUnit
#print axioms Exp7.K71Five.coe_alphaBarUnit
#print axioms Exp7.K71Five.ratioAt_two
#print axioms Exp7.K71Five.ratioAt_compatible
#print axioms Exp7.K71Five.ratioAt_one
#print axioms Exp7.K71Five.ratioAt_reduce25
#print axioms Exp7.K71Five.ratioAt_order
#print axioms Exp7.K71Five.ratioAt_generates
#print axioms Exp7.K71Five.unitCoordinates_one
#print axioms Exp7.SplitSubmodules.SplitData.scalar_surjective
#print axioms Exp7.SplitSubmodules.SplitData.projection_surjective
#print axioms Exp7.SplitSubmodules.SplitData.common_kernel_mem
#print axioms Exp7.SplitSubmodules.SplitData.mem_line
#print axioms Exp7.SplitSubmodules.SplitData.common_kernel_mem_line
#print axioms Exp7.SplitSubmodules.SplitData.line_one
#print axioms Exp7.SplitSubmodules.SplitData.line_injective
#print axioms Exp7.SplitSubmodules.SplitData.line_mul
#print axioms Exp7.SplitSubmodules.SplitData.exists_line
#print axioms Exp7.SplitSubmodules.SplitData.unitsEquiv_val
#print axioms Exp7.K71Split.splitResidue_apply
#print axioms Exp7.K71Split.conjugateResidue_apply
#print axioms Exp7.K71Split.splitPair_fst
#print axioms Exp7.K71Split.splitPair_snd
#print axioms Exp7.K71Split.residue_difference
#print axioms Exp7.K71Split.mem_order_iff_diagonal
#print axioms Exp7.K71Split.splitPair_surjective
#print axioms Exp7.K71Split.splitPair_eq_zero_iff
#print axioms Exp7.K71Split.splitPair_ker
#print axioms Exp7.K71Split.conductorQuotient_card
#print axioms Exp7.K71Split.splitPair_order
#print axioms Exp7.K71Split.conjugateResidue_compatible
#print axioms Exp7.K71Split.invertibleSubmodules_card
#print axioms Exp7.K71Relative.isUnit_iff_eq_one_or_neg_one
#print axioms Exp7.K71Relative.principal_submodule_eq_one
#print axioms Exp7.K71Relative.principal_submodule_range
#print axioms Exp7.K71Relative.unitsToPic_injective
#print axioms Exp7.K71Relative.mem_one_iff
#print axioms Exp7.K71Relative.conductor_le_unitSubmodule
#print axioms Exp7.K71ClassMap.coe_beta
#print axioms Exp7.K71ClassMap.beta_mul_conjugate
#print axioms Exp7.K71ClassMap.idealTwo_mul_bar
#print axioms Exp7.K71ClassMap.idealTwo_isUnit
#print axioms Exp7.K71ClassMap.coe_twoIdealUnit
#print axioms Exp7.K71ClassMap.idealTwo_map
#print axioms Exp7.K71ClassMap.extend_twoClass
#print axioms Exp7.K71ClassMap.extend_surjective
#print axioms Exp7.K71ClassMap.extend_transition
#print axioms Exp7.K71ClassMap.extend_five_power_surjective
#print axioms Exp7.K71ClassMap.invertible_baseChange_injective
#print axioms Exp7.K71ClassMap.pic_map_unitsToPic_of_span
#print axioms Exp7.K71ClassMap.equivPic_mk
#print axioms Exp7.K71ClassMap.unitsToPic_mapEquiv
#print axioms Exp7.K71ClassMap.equivPic_mk_of_fractionRing
#print axioms Exp7.K71ClassMap.canonical_span_eq_extended
#print axioms Exp7.K71ClassMap.equivPic_extendedHom
#print axioms Exp7.K71ClassMap.equivPic_extend
#print axioms Exp7.K71ClassMap.pic_generator_lifts
#print axioms Exp7.K71ClassMap.pic_extend_surjective
#print axioms Exp7.K71ClassMap.pic_extend_five_power_surjective
#print axioms Exp7.K71RingClass.kernel_card_totient
#print axioms Exp7.K71RingClass.kernel_card
#print axioms Exp7.K71RingClass.cyclicKernelCoordinates_one
#print axioms Exp7.K71RingClass.kernelGenerator_order
#print axioms Exp7.K71RingClass.maximal_picard_card
#print axioms Exp7.K71RingClass.picard_card_totient
#print axioms Exp7.K71RingClass.class_number_totient
#print axioms Exp7.K71RingClass.class_number
#print axioms Exp7.K71RingClass.class_number_25
#print axioms Exp7.K71RingClass.kernel_cyclic
#print axioms Exp7.K71RingClass.picard_cyclic
#print axioms Exp7.K71RingClass.class_group_cyclic
#print axioms Exp7.K71NormTwo.residueTwo_apply
#print axioms Exp7.K71NormTwo.residueTwo_beta
#print axioms Exp7.K71NormTwo.residueTwo_surjective
#print axioms Exp7.K71NormTwo.residueTwo_ker
#print axioms Exp7.K71NormTwo.quotientEquivZModTwo_apply_mk
#print axioms Exp7.K71NormTwo.idealTwo_quotient_card
#print axioms Exp7.K71NormTwo.idealTwo_cardQuot
#print axioms Exp7.K71NormTwo.idealTwo_index
#print axioms Exp7.K71NormTwo.idealTwo_isMaximal
#print axioms Exp7.K71NormTwo.idealTwo_isPrime
#print axioms Exp7.K71NormTwo.idealTwo_coprime_bar
#print axioms Exp7.K71Boundary.conductor_mul_mem_of_mem_map
#print axioms Exp7.K71Boundary.comap_map_eq_of_coprime
#print axioms Exp7.K71Boundary.idealTwo_seventh_eq_comap
#print axioms Exp7.K71Boundary.coe_alphaResidueUnit
#print axioms Exp7.K71Boundary.coe_alphaBarResidueUnit
#print axioms Exp7.K71Boundary.ratioAt_eq
#print axioms Exp7.K71Boundary.alpha_mul_inverse_ratio
#print axioms Exp7.K71Boundary.mem_inverseLine_iff
#print axioms Exp7.K71Boundary.alpha_ne_zero
#print axioms Exp7.K71Boundary.inverseLineToSeventh_bijective
#print axioms Exp7.K71Boundary.twoClass_seventh_pic
#print axioms Exp7.K71Boundary.twoClass_seventh_kernel
#print axioms Exp7.K71Boundary.twoClass_seventh_order
#print axioms Exp7.K71Boundary.twoClass_order
#print axioms Exp7.K71Boundary.twoClass_generates
#print axioms Exp7.K71Boundary.normTwoCoordinates_one
#print axioms Exp7.K71Transitions.idealTwo_map_inclusion
#print axioms Exp7.K71Transitions.transition_twoClass
#print axioms Exp7.K71Transitions.levelTransition_class
#print axioms Exp7.K71Transitions.extend_levelClass
#print axioms Exp7.K71Tower.residueReduction_intCast
#print axioms Exp7.K71Tower.residueReduction_surjective
#print axioms Exp7.K71Tower.normTwoCoordinates_intCast
#print axioms Exp7.K71Tower.transition_coordinates
#print axioms Exp7.K71Tower.towerTransition_surjective
#print axioms Exp7.K71Tower.fivePrimaryCoordinate_intCast
#print axioms Exp7.K71Tower.fivePrimaryCoordinate_class
#print axioms Exp7.K71Tower.fivePrimaryCoordinate_surjective
#print axioms Exp7.K71Tower.fivePrimaryCoordinate_kernel_card
#print axioms Exp7.K71Tower.fivePrimaryCoordinate_compatible
#print axioms Exp7.K71Kernel.equivPic_boundary
#print axioms Exp7.K71Kernel.boundary_injective
#print axioms Exp7.K71Kernel.extend_boundary
#print axioms Exp7.K71Kernel.boundary_range
#print axioms Exp7.K71Kernel.boundary_extend_exact
#print axioms Exp7.K71Kernel.extend_eq_one_iff
#print axioms Exp7.K71Kernel.kernel_card_totient
#print axioms Exp7.K71Kernel.kernel_card
#print axioms Exp7.K71Kernel.short_exact

#check Exp7.K71Order.mem_order_iff
#check Exp7.K71Order.mem_order_iff_exists
#check Exp7.K71Order.intCast_mem_order
#check Exp7.K71Order.mul_mem_order
#check Exp7.K71Order.order_one
#check Exp7.K71Order.order_le_iff_dvd
#check Exp7.K71Order.order_pow_succ_le
#check Exp7.K71Order.order_ne_top
#check Exp7.K71Order.imMod_surjective
#check Exp7.K71Order.imMod_ker
#check Exp7.K71Order.order_index
#check Exp7.K71Order.mem_conductorIdeal_iff
#check Exp7.K71Order.conductorIdeal_subset_order
#check Exp7.K71Order.ideal_le_conductorIdeal_iff
#check Exp7.K71Order.mem_span_conductor_iff
#check Exp7.K71Order.conductorIdeal_eq_span
#check Exp7.K71Order.realMod_surjective
#check Exp7.K71Order.realMod_ker
#check Exp7.K71Order.conductorQuotient_card
#check Exp7.K71Order.algebraMap_order_apply
#check Exp7.K71Order.modelMap_re
#check Exp7.K71Order.modelMap_im
#check Exp7.K71Order.modelMap_injective
#check Exp7.K71Order.modelMap_range
#check Exp7.K71Order.model_discriminant
#check Exp7.K71Order.algebraMap_fraction_apply
#check Exp7.K71Order.order_isFractionRing
#check Exp7.K71Five.units_card
#check Exp7.K71Five.fourth_power_order_of_reduce25
#check Exp7.K71Five.order_of_reduce25
#check Exp7.K71Five.generates_of_reduce25
#check Exp7.K71Five.existsUnique_omega
#check Exp7.K71Five.omegaFive_relation
#check Exp7.K71Five.omegaFive_congr
#check Exp7.K71Five.omegaResidue_relation
#check Exp7.K71Five.omegaResidue_discriminant
#check Exp7.K71Five.rootDifference_isUnit
#check Exp7.K71Five.omegaResidue_compatible
#check Exp7.K71Five.omegaResidue_one
#check Exp7.K71Five.omegaResidue_two
#check Exp7.K71Five.splitPadic_omega
#check Exp7.K71Five.splitResidue_omega
#check Exp7.K71Five.splitResidue_compatible
#check Exp7.K71Five.splitResidue_two
#check Exp7.K71Five.principal_images_units
#check Exp7.K71Five.coe_alphaUnit
#check Exp7.K71Five.coe_alphaBarUnit
#check Exp7.K71Five.ratioAt_two
#check Exp7.K71Five.ratioAt_compatible
#check Exp7.K71Five.ratioAt_one
#check Exp7.K71Five.ratioAt_reduce25
#check Exp7.K71Five.ratioAt_order
#check Exp7.K71Five.ratioAt_generates
#check Exp7.K71Five.unitCoordinates_one
#check Exp7.SplitSubmodules.SplitData.scalar_surjective
#check Exp7.SplitSubmodules.SplitData.projection_surjective
#check Exp7.SplitSubmodules.SplitData.common_kernel_mem
#check Exp7.SplitSubmodules.SplitData.mem_line
#check Exp7.SplitSubmodules.SplitData.common_kernel_mem_line
#check Exp7.SplitSubmodules.SplitData.line_one
#check Exp7.SplitSubmodules.SplitData.line_injective
#check Exp7.SplitSubmodules.SplitData.line_mul
#check Exp7.SplitSubmodules.SplitData.exists_line
#check Exp7.SplitSubmodules.SplitData.unitsEquiv_val
#check Exp7.K71Split.splitResidue_apply
#check Exp7.K71Split.conjugateResidue_apply
#check Exp7.K71Split.splitPair_fst
#check Exp7.K71Split.splitPair_snd
#check Exp7.K71Split.residue_difference
#check Exp7.K71Split.mem_order_iff_diagonal
#check Exp7.K71Split.splitPair_surjective
#check Exp7.K71Split.splitPair_eq_zero_iff
#check Exp7.K71Split.splitPair_ker
#check Exp7.K71Split.conductorQuotient_card
#check Exp7.K71Split.splitPair_order
#check Exp7.K71Split.conjugateResidue_compatible
#check Exp7.K71Split.invertibleSubmodules_card
#check Exp7.K71Relative.isUnit_iff_eq_one_or_neg_one
#check Exp7.K71Relative.principal_submodule_eq_one
#check Exp7.K71Relative.principal_submodule_range
#check Exp7.K71Relative.unitsToPic_injective
#check Exp7.K71Relative.mem_one_iff
#check Exp7.K71Relative.conductor_le_unitSubmodule
#check Exp7.K71ClassMap.coe_beta
#check Exp7.K71ClassMap.beta_mul_conjugate
#check Exp7.K71ClassMap.idealTwo_mul_bar
#check Exp7.K71ClassMap.idealTwo_isUnit
#check Exp7.K71ClassMap.coe_twoIdealUnit
#check Exp7.K71ClassMap.idealTwo_map
#check Exp7.K71ClassMap.extend_twoClass
#check Exp7.K71ClassMap.extend_surjective
#check Exp7.K71ClassMap.extend_transition
#check Exp7.K71ClassMap.extend_five_power_surjective
#check Exp7.K71ClassMap.invertible_baseChange_injective
#check Exp7.K71ClassMap.pic_map_unitsToPic_of_span
#check Exp7.K71ClassMap.equivPic_mk
#check Exp7.K71ClassMap.unitsToPic_mapEquiv
#check Exp7.K71ClassMap.equivPic_mk_of_fractionRing
#check Exp7.K71ClassMap.canonical_span_eq_extended
#check Exp7.K71ClassMap.equivPic_extendedHom
#check Exp7.K71ClassMap.equivPic_extend
#check Exp7.K71ClassMap.pic_generator_lifts
#check Exp7.K71ClassMap.pic_extend_surjective
#check Exp7.K71ClassMap.pic_extend_five_power_surjective
#check Exp7.K71RingClass.kernel_card_totient
#check Exp7.K71RingClass.kernel_card
#check Exp7.K71RingClass.cyclicKernelCoordinates_one
#check Exp7.K71RingClass.kernelGenerator_order
#check Exp7.K71RingClass.maximal_picard_card
#check Exp7.K71RingClass.picard_card_totient
#check Exp7.K71RingClass.class_number_totient
#check Exp7.K71RingClass.class_number
#check Exp7.K71RingClass.class_number_25
#check Exp7.K71RingClass.kernel_cyclic
#check Exp7.K71RingClass.picard_cyclic
#check Exp7.K71RingClass.class_group_cyclic
#check Exp7.K71NormTwo.residueTwo_apply
#check Exp7.K71NormTwo.residueTwo_beta
#check Exp7.K71NormTwo.residueTwo_surjective
#check Exp7.K71NormTwo.residueTwo_ker
#check Exp7.K71NormTwo.quotientEquivZModTwo_apply_mk
#check Exp7.K71NormTwo.idealTwo_quotient_card
#check Exp7.K71NormTwo.idealTwo_cardQuot
#check Exp7.K71NormTwo.idealTwo_index
#check Exp7.K71NormTwo.idealTwo_isMaximal
#check Exp7.K71NormTwo.idealTwo_isPrime
#check Exp7.K71NormTwo.idealTwo_coprime_bar
#check Exp7.K71Boundary.conductor_mul_mem_of_mem_map
#check Exp7.K71Boundary.comap_map_eq_of_coprime
#check Exp7.K71Boundary.idealTwo_seventh_eq_comap
#check Exp7.K71Boundary.coe_alphaResidueUnit
#check Exp7.K71Boundary.coe_alphaBarResidueUnit
#check Exp7.K71Boundary.ratioAt_eq
#check Exp7.K71Boundary.alpha_mul_inverse_ratio
#check Exp7.K71Boundary.mem_inverseLine_iff
#check Exp7.K71Boundary.alpha_ne_zero
#check Exp7.K71Boundary.inverseLineToSeventh_bijective
#check Exp7.K71Boundary.twoClass_seventh_pic
#check Exp7.K71Boundary.twoClass_seventh_kernel
#check Exp7.K71Boundary.twoClass_seventh_order
#check Exp7.K71Boundary.twoClass_order
#check Exp7.K71Boundary.twoClass_generates
#check Exp7.K71Boundary.normTwoCoordinates_one
#check Exp7.K71Transitions.idealTwo_map_inclusion
#check Exp7.K71Transitions.transition_twoClass
#check Exp7.K71Transitions.levelTransition_class
#check Exp7.K71Transitions.extend_levelClass
#check Exp7.K71Tower.residueReduction_intCast
#check Exp7.K71Tower.residueReduction_surjective
#check Exp7.K71Tower.normTwoCoordinates_intCast
#check Exp7.K71Tower.transition_coordinates
#check Exp7.K71Tower.towerTransition_surjective
#check Exp7.K71Tower.fivePrimaryCoordinate_intCast
#check Exp7.K71Tower.fivePrimaryCoordinate_class
#check Exp7.K71Tower.fivePrimaryCoordinate_surjective
#check Exp7.K71Tower.fivePrimaryCoordinate_kernel_card
#check Exp7.K71Tower.fivePrimaryCoordinate_compatible
#check Exp7.K71Kernel.equivPic_boundary
#check Exp7.K71Kernel.boundary_injective
#check Exp7.K71Kernel.extend_boundary
#check Exp7.K71Kernel.boundary_range
#check Exp7.K71Kernel.boundary_extend_exact
#check Exp7.K71Kernel.extend_eq_one_iff
#check Exp7.K71Kernel.kernel_card_totient
#check Exp7.K71Kernel.kernel_card
#check Exp7.K71Kernel.short_exact
