import YangMills.Basic
import YangMills.Animals
import YangMills.ToggleAlgebra
import YangMills.DressingSeries
import YangMills.Sectors
import YangMills.Toggle
import YangMills.Dressing
import YangMills.Clock
import YangMills.CombesThomas
import YangMills.Grading
import YangMills.SUn
import YangMills.Simple
import YangMills.Circuits
import YangMills.Cut
import YangMills.LevelCut
import YangMills.Floors
import YangMills.FloorRank2
import YangMills.FloorRank3
import YangMills.FloorRank4
import YangMills.Perturb
import YangMills.Growth
import YangMills.Branch
import YangMills.Variational
import YangMills.Flow
import YangMills.FlowUp
import YangMills.Spin
import YangMills.CutSub
import YangMills.Tensor
import YangMills.CG
import YangMills.CGDecomp
import YangMills.CGSecond
import YangMills.CGDet
import YangMills.CGGen
import YangMills.CGThird
import YangMills.KerE
import YangMills.CGStr
import YangMills.WeightSpace
import YangMills.PieceWeight
import YangMills.CGKer
import YangMills.WeightProj
import YangMills.CGComplete

/-!
# YangMills.Audit

Axiom audit of every certified declaration of the companion article
*The mass of Yang--Mills*.
-/

#print axioms YangMills.plaqLinks_isMask
#print axioms YangMills.even_incidence_symmDiff
#print axioms YangMills.isMask_toggle
#print axioms YangMills.parity_cutX_toggle
#print axioms YangMills.parity_cutY_toggle
#print axioms YangMills.plaqLinks_card
#print axioms YangMills.signGauge_plaq_toggle
#print axioms YangMills.invariant_graph
#print axioms YangMills.clock_eigenvector
#print axioms YangMills.clock_eigenvalues_distinct
#print axioms YangMills.signGauge_plaq_toggleSign
#print axioms YangMills.clockGap_pos

#print axioms YangMills.resolvent_perturb
#print axioms YangMills.delta_norm_bound
#print axioms YangMills.combes_thomas

/-! The grading and the `SU(n)` Casimir (`tensor-geometry-yang-mills.tex`) -/
#print axioms YangMills.reach_le
#print axioms YangMills.reach_zero_le
#print axioms YangMills.reach_trans
#print axioms YangMills.level_eq_firstRow
#print axioms YangMills.casimir2_sl2
#print axioms YangMills.su2_ramp
#print axioms YangMills.casimir2_su3
#print axioms YangMills.su3_casimir_values
#print axioms YangMills.su3_not_monotone
#print axioms YangMills.su3_floor_even
#print axioms YangMills.su3_floor_odd
#print axioms YangMills.casimir2_su4_form
#print axioms YangMills.su4_floor_one
#print axioms YangMills.su4_floor_two
#print axioms YangMills.su4_floor_three
#print axioms YangMills.su4_floor_four

/-! A general compact simple group: the step lemma and `G₂` -/
#print axioms YangMills.step_le
#print axioms YangMills.finite_level_set
#print axioms YangMills.card_level_set_le
#print axioms YangMills.card_level_le_choose
#print axioms YangMills.card_level_choose
#print axioms YangMills.g2_casimir
#print axioms YangMills.g2_floor_one
#print axioms YangMills.g2_floor_two
#print axioms YangMills.g2_floor_three
#print axioms YangMills.g2_floor_four

/-! The circuit algebra for `SU(2)` -/
#print axioms YangMills.mul_trace_sub_self
#print axioms YangMills.trace_mul_add_trace_mul_inv

/-! The level cut -/
#print axioms YangMills.coefMat_level_le
#print axioms YangMills.coefMat_trunc
#print axioms YangMills.sum_coefMat
#print axioms YangMills.sum_coefMat_trunc
#print axioms YangMills.cut_spec

/-! The evenness of the series when a sign grading exists -/
#print axioms YangMills.coefMat_parity
#print axioms YangMills.coefMat_diag_odd_zero
#print axioms YangMills.trace_coefMat_odd_zero

/-! The perturbative level bound -/
#print axioms YangMills.supp_vk
#print axioms YangMills.series_agree
#print axioms YangMills.series_unique
#print axioms YangMills.pert_rec
#print axioms YangMills.pertE_cut
#print axioms YangMills.pertE_one
#print axioms YangMills.pertV_one
#print axioms YangMills.pertE_two
#print axioms YangMills.pert_order
#print axioms YangMills.pert_sign_grading

/-! The ground energy and the gap are spectral points -/
#print axioms YangMills.Cut.ground_le
#print axioms YangMills.Cut.ground_mem
#print axioms YangMills.Cut.gap_nonneg
#print axioms YangMills.Cut.gap_eq_excess
#print axioms YangMills.Cut.gap_eq_zero_iff
#print axioms YangMills.Cut.gap_pos_of_exists_gt

/-! The Casimir floors of `Sp(2)`, `Sp(3)`, `SO(7)`, `F₄` -/
#print axioms YangMills.sp2_floor_one
#print axioms YangMills.sp2_floor_two
#print axioms YangMills.sp2_floor_three
#print axioms YangMills.sp2_floor_four
#print axioms YangMills.sp2_adjoint
#print axioms YangMills.sp3_floor_one
#print axioms YangMills.sp3_floor_two
#print axioms YangMills.sp3_floor_three
#print axioms YangMills.sp3_floor_four
#print axioms YangMills.sp3_adjoint
#print axioms YangMills.so7_floor_one
#print axioms YangMills.so7_floor_two
#print axioms YangMills.so7_floor_three
#print axioms YangMills.so7_floor_four
#print axioms YangMills.so7_adjoint
#print axioms YangMills.f4_floor_one
#print axioms YangMills.f4_floor_two
#print axioms YangMills.f4_floor_three
#print axioms YangMills.f4_floor_four
#print axioms YangMills.f4_adjoint

/-! Auxiliary declarations: the cut projector, the construction of the series -/
#print axioms YangMills.coefMat_zero_of_lt
#print axioms YangMills.levProj_mul_apply
#print axioms YangMills.mul_levProj_apply
#print axioms YangMills.cutEntry
#print axioms YangMills.cutEntry_of_le
#print axioms YangMills.cutEntry_of_not_le_right
#print axioms YangMills.cutEntry_of_not_le_left
#print axioms YangMills.pertE_zero
#print axioms YangMills.pertV_zero
#print axioms YangMills.pertState_value
#print axioms YangMills.pertV_succ
#print axioms YangMills.pertE_succ
#print axioms YangMills.pertV_succ_i0
#print axioms YangMills.sum_pertV_zero
#print axioms YangMills.Cut.K_isHermitian
#print axioms YangMills.Cut.gap_eq_sInf_excess
#print axioms YangMills.Cut.excess_finite
#print axioms YangMills.pert_scale
#print axioms YangMills.pertE_smul_zero
#print axioms YangMills.pertV_smul_zero

/-! The Catalan majorant and the convergence radius -/
#print axioms YangMills.pertE_step
#print axioms YangMills.catalan_split
#print axioms YangMills.sum_Icc_one_eq_sum_range
#print axioms YangMills.catalan_Icc
#print axioms YangMills.catalan_le_four_pow
#print axioms YangMills.pert_bound
#print axioms YangMills.pertE_bound_geom
#print axioms YangMills.pertV_bound_geom
#print axioms YangMills.ne_of_gap
#print axioms YangMills.summable_pertE
#print axioms YangMills.summable_pertV
#print axioms YangMills.summable_pertE_abs
#print axioms YangMills.summable_pertV_abs
#print axioms YangMills.tsum_succ_eq
#print axioms YangMills.sum_range_mul_lam
#print axioms YangMills.tsum_eigen_equation
#print axioms YangMills.tsum_eigen_rayleigh
#print axioms YangMills.tsum_eigen_rayleigh_div
#print axioms YangMills.pertE_two_nonpos
#print axioms YangMills.quad_form_bound
#print axioms YangMills.tsum_eigen_mem
#print axioms YangMills.pertV_vacuum_ge
#print axioms YangMills.pertV_norm_ne
#print axioms YangMills.tsum_eigen_mem'
#print axioms YangMills.tsum_abs_le_geom

/-! The eigenpair branch: bounds and uniqueness -/
#print axioms YangMills.eigen_energy_le
#print axioms YangMills.eigen_vec_le
#print axioms YangMills.eigen_unique
#print axioms YangMills.pertE_near
#print axioms YangMills.eigen_unique_series
#print axioms YangMills.eigen_at_max
#print axioms YangMills.normalise_eigen
#print axioms YangMills.pertE_close
#print axioms YangMills.eigen_branch_is_least
#print axioms YangMills.compress_row_le
#print axioms YangMills.compress_symm
#print axioms YangMills.cut_branch_is_least
#print axioms YangMills.cut_bound_uniform
#print axioms YangMills.eigen_vacuum_ne
#print axioms YangMills.eigen_branch_simple
#print axioms YangMills.eigen_branch_gap
#print axioms YangMills.cut_branch_gap
#print axioms YangMills.cut_branch_simple
#print axioms YangMills.cut_ground_converges
#print axioms YangMills.branch_summary

#print axioms YangMills.branchMat_mulVec
#print axioms YangMills.branchMat_quad
#print axioms YangMills.branchMat_isHermitian
#print axioms YangMills.rayleigh_min
#print axioms YangMills.rayleigh_min_div
#print axioms YangMills.rayleigh_attained
#print axioms YangMills.cut_rayleigh_min
#print axioms YangMills.branch_energy_lipschitz

#print axioms YangMills.mulVec_eq_zero_of_posSemidef
#print axioms YangMills.branchMat_sub_posSemidef
#print axioms YangMills.rayleigh_eq_iff
#print axioms YangMills.branch_energy_le_vacuum

#print axioms YangMills.euc_inner_eq_sum
#print axioms YangMills.euc_norm_sq
#print axioms YangMills.eucLin_apply
#print axioms YangMills.quadForm_eigenbasis
#print axioms YangMills.rayleigh_gap_form
#print axioms YangMills.rayleigh_lt_of_not_mem
#print axioms YangMills.rayleigh_gap_div
#print axioms YangMills.rayleigh_gap_proj

#print axioms YangMills.halvingMap
#print axioms YangMills.exists_halving_point
#print axioms YangMills.halving_point_unique
#print axioms YangMills.existsUnique_halving_point

/-! The halving point at the upper (zero-gap) end of the flow -/
#print axioms YangMills.halvingMap_tendsto_zero_up
#print axioms YangMills.continuousOn_halvingMap_Icc
#print axioms YangMills.exists_halvingMap_lt
#print axioms YangMills.range_subset_up
#print axioms YangMills.exists_halving_point_up
#print axioms YangMills.halving_point_unique_up
#print axioms YangMills.existsUnique_halving_point_up
#print axioms YangMills.exists_halving_step_up
#print axioms YangMills.exists_halving_iterate_up

/-! The spin-j space and the sl2 action -/
#print axioms YangMills.spinSpace
#print axioms YangMills.mem_spinSpace
#print axioms YangMills.finsuppFin2Equiv
#print axioms YangMills.degree_finsupp_fin2
#print axioms YangMills.degreeFin2Equiv
#print axioms YangMills.spinSpace_finrank
#print axioms YangMills.pderiv_comm_poly
#print axioms YangMills.homog_X_mul_pderiv
#print axioms YangMills.spinE
#print axioms YangMills.spinF
#print axioms YangMills.spinH
#print axioms YangMills.spinE_mem
#print axioms YangMills.spinF_mem
#print axioms YangMills.spinH_mem
#print axioms YangMills.spinE_comm_spinF
#print axioms YangMills.spinH_comm_spinE
#print axioms YangMills.spinH_comm_spinF
#print axioms YangMills.spinCasimir
#print axioms YangMills.spinD
#print axioms YangMills.spinE_apply
#print axioms YangMills.spinF_apply
#print axioms YangMills.spinH_apply
#print axioms YangMills.spinD_apply
#print axioms YangMills.spinH_spinH_apply
#print axioms YangMills.spinE_spinF_apply
#print axioms YangMills.spinF_spinE_apply
#print axioms YangMills.spinD_spinD_apply
#print axioms YangMills.spinCasimir_eq
#print axioms YangMills.spinD_monomial
#print axioms YangMills.spinD_spinD_monomial
#print axioms YangMills.spinCasimir_monomial
#print axioms YangMills.spinH_X0_pow
#print axioms YangMills.spinE_X0_pow
#print axioms YangMills.spinCasimir_apply
#print axioms YangMills.spinWeight
#print axioms YangMills.pderiv_X0_pow
#print axioms YangMills.pderiv_0_X1_pow
#print axioms YangMills.spinF_X0_pow_mul_X1_pow
#print axioms YangMills.X0_pow_mul_X1_pow_eq_monomial
#print axioms YangMills.spinWeight_eq
#print axioms YangMills.spinWeight_mem
#print axioms YangMills.spinWeight_linearIndependent
#print axioms YangMills.spinWeight_span
#print axioms YangMills.spinWeightBasis
#print axioms YangMills.spinWeightBasis_apply
#print axioms YangMills.spinWeightBasis_apply_coe

/-! The cut as a subspace: invariance and the eigenvector in the cut -/
#print axioms YangMills.cutSub
#print axioms YangMills.mem_cutSub
#print axioms YangMills.cutSub_invariant
#print axioms YangMills.cutSub_exists_eigenvector

/-! The diagonal sl2 action on a tensor square of binary forms -/
#print axioms YangMills.tensorE
#print axioms YangMills.tensorF
#print axioms YangMills.tensorH
#print axioms YangMills.tensorE_tmul
#print axioms YangMills.tensorF_tmul
#print axioms YangMills.tensorH_tmul
#print axioms YangMills.spinE_comm_spinF_apply
#print axioms YangMills.spinH_comm_spinE_apply
#print axioms YangMills.spinH_comm_spinF_apply
#print axioms YangMills.tensorE_comm_tensorF
#print axioms YangMills.tensorH_comm_tensorE
#print axioms YangMills.tensorH_comm_tensorF
#print axioms YangMills.tensorE_high
#print axioms YangMills.tensorH_high

/-! The Clebsch-Gordan step: `V_{j+k}` injects into `V_j ⊗ V_k` -/
#print axioms YangMills.spinF_spinWeight
#print axioms YangMills.spinWeight_eq_zero_of_lt
#print axioms YangMills.tFL
#print axioms YangMills.tFR
#print axioms YangMills.tensorF_eq_tFL_add_tFR
#print axioms YangMills.commute_tFL_tFR
#print axioms YangMills.tFL_pow_apply
#print axioms YangMills.tFR_pow_apply
#print axioms YangMills.tensorF_pow_X0_tmul
#print axioms YangMills.tensorF_pow_X0_tmul_eq_zero
#print axioms YangMills.mulTensor
#print axioms YangMills.mulTensor_tmul
#print axioms YangMills.spinF_mul
#print axioms YangMills.mulTensor_tensorF_comp
#print axioms YangMills.mulTensor_tensorF_apply
#print axioms YangMills.mulTensor_tensorF_pow_X0
#print axioms YangMills.spinH_spinWeight
#print axioms YangMills.spinE_spinWeight_succ
#print axioms YangMills.tensorH_comm_tensorF_apply
#print axioms YangMills.tensorE_comm_tensorF_apply
#print axioms YangMills.tensorH_tensorF_pow_X0
#print axioms YangMills.tensorE_tensorF_pow_X0_succ
#print axioms YangMills.cgMap
#print axioms YangMills.cgMap_spinWeight
#print axioms YangMills.cgMap_high
#print axioms YangMills.spinFSub
#print axioms YangMills.spinFSub_apply_coe
#print axioms YangMills.spinFSub_eq
#print axioms YangMills.spinHSub
#print axioms YangMills.spinHSub_apply_coe
#print axioms YangMills.spinHSub_eq
#print axioms YangMills.spinESub
#print axioms YangMills.spinESub_apply_coe
#print axioms YangMills.spinESub_eq
#print axioms YangMills.cgMap_spinF
#print axioms YangMills.mulTensor_cgMap
#print axioms YangMills.cgMap_injective
#print axioms YangMills.cgMap_spinH
#print axioms YangMills.cgMap_spinE

/-! The graded piece `V_j ⊗ V_k`: monomial basis, dimension, second highest weight, dimension count -/
#print axioms YangMills.monoTensor
#print axioms YangMills.tensorPiece
#print axioms YangMills.monoTensor_mem
#print axioms YangMills.monoTensor_mem_nat
#print axioms YangMills.pderiv_X1_pow
#print axioms YangMills.pderiv_1_X0_pow
#print axioms YangMills.spinE_X0_pow_mul_X1_pow
#print axioms YangMills.spinH_monomial
#print axioms YangMills.spinH_X0_pow_mul_X1_pow
#print axioms YangMills.tensorH_monoTensor
#print axioms YangMills.spinF_mono
#print axioms YangMills.spinE_mono
#print axioms YangMills.tensorF_monoTensor_mem
#print axioms YangMills.tensorPiece_tensorF
#print axioms YangMills.tensorE_monoTensor_mem
#print axioms YangMills.tensorPiece_tensorE
#print axioms YangMills.monoIndex
#print axioms YangMills.monoIndex_injective
#print axioms YangMills.basisMonomials_monoIndex
#print axioms YangMills.tensorBasis_apply_monoIndex
#print axioms YangMills.monoTensor_linearIndependent
#print axioms YangMills.tensorMonomialBasis
#print axioms YangMills.tensorMonomialBasis_apply
#print axioms YangMills.tensorPiece_finrank
#print axioms YangMills.tensorF_pow_mem_tensorPiece
#print axioms YangMills.high_mem_tensorPiece
#print axioms YangMills.cgMap_spinWeightBasis
#print axioms YangMills.cgMap_mem_tensorPiece
#print axioms YangMills.nextHigh
#print axioms YangMills.spinE_X0_pow_mul_X1
#print axioms YangMills.spinH_X0_pow_mul_X1
#print axioms YangMills.tensorE_nextHigh
#print axioms YangMills.tensorH_nextHigh
#print axioms YangMills.nextHigh_mem_tensorPiece
#print axioms YangMills.nextHigh_ne_zero
#print axioms YangMills.mulTensor_nextHigh
#print axioms YangMills.nextHigh_not_mem_range
#print axioms YangMills.finrank_sum_aux
#print axioms YangMills.tensorPiece_finrank_sum
#print axioms YangMills.tensorPiece_finrank_eq_sum

/-! The second Clebsch-Gordan summand `V_{j+k-2}`: the `tensorF`-string through `nextHigh` -/
#print axioms YangMills.tensorH_tensorF_pow_nextHigh
#print axioms YangMills.tensorE_tensorF_pow_nextHigh_succ
#print axioms YangMills.tensorF_pow_nextHigh_ne_zero
#print axioms YangMills.spinF_pow_X0_pow_mul_X1_pow
#print axioms YangMills.spinF_pow_X0_pow_mul_X1_pow_eq_zero
#print axioms YangMills.spinF_pow_X0_pow_mul_X1
#print axioms YangMills.spinF_pow_X0_pow_mul_X1_eq_zero
#print axioms YangMills.tensorF_pow_tmul
#print axioms YangMills.tensorF_pow_nextHigh_eq_zero
#print axioms YangMills.cgMap₂
#print axioms YangMills.cgMap₂_spinWeight
#print axioms YangMills.cgMap₂_high
#print axioms YangMills.cgMap₂_spinF
#print axioms YangMills.cgMap₂_spinH
#print axioms YangMills.cgMap₂_spinE
#print axioms YangMills.linearIndependent_tensorF_nextHigh
#print axioms YangMills.cgMap₂_injective
#print axioms YangMills.mulTensor_tensorF_pow
#print axioms YangMills.mulTensor_cgMap₂
#print axioms YangMills.disjoint_range_cgMap_cgMap₂
#print axioms YangMills.finrank_range_sup

/-! The determinant vector and the third highest-weight vector of the graded piece -/
#print axioms YangMills.spinE_X0
#print axioms YangMills.spinE_X1
#print axioms YangMills.spinF_X0
#print axioms YangMills.spinF_X1
#print axioms YangMills.spinH_X0
#print axioms YangMills.spinH_X1
#print axioms YangMills.basisMonomials_add_single
#print axioms YangMills.basisTensor_mul
#print axioms YangMills.tensorBasis_X0_X1
#print axioms YangMills.tensorBasis_X1_X0
#print axioms YangMills.detVec
#print axioms YangMills.tensorE_detVec
#print axioms YangMills.tensorH_detVec
#print axioms YangMills.tensorF_detVec
#print axioms YangMills.mulTensor_detVec
#print axioms YangMills.detVec_ne_zero
#print axioms YangMills.detVec_mem_tensorPiece_one
#print axioms YangMills.monoIndex_eq_single_zero_one
#print axioms YangMills.monoIndex_eq_single_one_one
#print axioms YangMills.detVec_not_mem_tensorPiece
#print axioms YangMills.detVec_mem_tensorPiece_iff
#print axioms YangMills.nextHigh₂
#print axioms YangMills.spinE_X0_pow_mul_X1_sq
#print axioms YangMills.spinH_X0_pow_mul_X1_sq
#print axioms YangMills.tensorH_X0_pow_mul_tmul
#print axioms YangMills.tensorE_nextHigh₂
#print axioms YangMills.tensorH_nextHigh₂
#print axioms YangMills.nextHigh₂_ne_zero
#print axioms YangMills.mulTensor_nextHigh₂
#print axioms YangMills.nextHigh₂_mem_tensorPiece
#print axioms YangMills.nextHigh₂_not_mem_range_cgMap
#print axioms YangMills.tensorH_tensorF_pow_nextHigh₂
#print axioms YangMills.tensorE_tensorF_pow_nextHigh₂_succ
#print axioms YangMills.tensorF_pow_nextHigh₂_ne_zero

/-! Weights on the graded piece and the highest-weight-vector theorem -/
#print axioms YangMills.tensorH_eigenvalue_of_mem_tensorPiece
#print axioms YangMills.tensorH_eigenvalue_le
#print axioms YangMills.tensorE_pow_eq_zero_of_mem_tensorPiece
#print axioms YangMills.tensorF_pow_eq_zero_of_mem_tensorPiece
#print axioms YangMills.exists_highest_weight_of_le
#print axioms YangMills.tensorE_pow_eq_zero_of_mem_tensorPiece'
#print axioms YangMills.exists_top_weight_of_le

/-! The general highest-weight vectors `detPow` and `topVec` of the graded piece -/
#print axioms YangMills.detPow
#print axioms YangMills.detPow_zero
#print axioms YangMills.detPow_one
#print axioms YangMills.tensorE_detPow
#print axioms YangMills.tensorH_detPow
#print axioms YangMills.mulTensor_detPow
#print axioms YangMills.detPow_ne_zero
#print axioms YangMills.detPow_mem_tensorPiece
#print axioms YangMills.topVec
#print axioms YangMills.topVec_zero
#print axioms YangMills.topVec_one
#print axioms YangMills.topVec_two
#print axioms YangMills.tensorE_topVec
#print axioms YangMills.tensorH_topVec
#print axioms YangMills.topVec_ne_zero
#print axioms YangMills.mulTensor_topVec
#print axioms YangMills.topVec_mem_tensorPiece
#print axioms YangMills.topVec_not_mem_range_cgMap
#print axioms YangMills.tensorH_tensorF_pow_topVec
#print axioms YangMills.linearIndependent_topVec

/-! The third Clebsch-Gordan summand `V_{j+k-4}`: the `tensorF`-string through `nextHigh₂` -/
#print axioms YangMills.tensorF_pow_nextHigh₂_eq_zero
#print axioms YangMills.cgMap₃
#print axioms YangMills.cgMap₃_spinWeight
#print axioms YangMills.cgMap₃_high
#print axioms YangMills.cgMap₃_spinF
#print axioms YangMills.cgMap₃_spinH
#print axioms YangMills.cgMap₃_spinE
#print axioms YangMills.linearIndependent_tensorF_nextHigh₂
#print axioms YangMills.cgMap₃_injective
#print axioms YangMills.mulTensor_cgMap₃
#print axioms YangMills.disjoint_range_cgMap_cgMap₃
#print axioms YangMills.finrank_range_sup₃

/-! Kernels of `e` and `f` on the spin space and of `tensorE` on the Clebsch-Gordan ranges -/
#print axioms YangMills.spinE_eq_zero_iff
#print axioms YangMills.spinF_eq_zero_iff
#print axioms YangMills.ker_tensorE_range_cgMap
#print axioms YangMills.ker_tensorE_range_cgMap₂
#print axioms YangMills.nextHigh_not_proportional_nextHigh₂
#print axioms YangMills.ker_tensorE_range_cgMap_top_two

/-! The `tensorF`-strings through `topVec j k r` and the general Clebsch-Gordan map `cgMapGen` -/
#print axioms YangMills.tensorE_tensorF_pow_topVec_succ
#print axioms YangMills.tensorF_pow_topVec_eq_zero
#print axioms YangMills.tensorF_pow_topVec_ne_zero
#print axioms YangMills.linearIndependent_tensorF_topVec
#print axioms YangMills.cgMapGen
#print axioms YangMills.cgMapGen_spinWeight
#print axioms YangMills.cgMapGen_high
#print axioms YangMills.cgMapGen_spinF
#print axioms YangMills.cgMapGen_spinH
#print axioms YangMills.cgMapGen_spinE
#print axioms YangMills.cgMapGen_injective
#print axioms YangMills.mulTensor_cgMapGen
#print axioms YangMills.cgMapGen_zero
#print axioms YangMills.cgMapGen_one
#print axioms YangMills.disjoint_range_cgMap_cgMapGen

/-! The `tensorH`-weight spaces of the graded piece and the weight multiplicities -/
#print axioms YangMills.weightSpace
#print axioms YangMills.mem_weightSpace
#print axioms YangMills.finrank_weightSpace
#print axioms YangMills.card_weightPairs
#print axioms YangMills.sum_finrank_weightSpace
#print axioms YangMills.finrank_weightSpace_top
#print axioms YangMills.finrank_weightSpace_eq

/-! The kernels of `tensorE` on the general Clebsch–Gordan summands and the
pairwise disjointness of the summands -/
#print axioms YangMills.cgMapGen_mem_tensorPiece
#print axioms YangMills.ker_tensorE_range_cgMapGen
#print axioms YangMills.topVec_not_proportional
#print axioms YangMills.disjoint_range_cgMapGen
#print axioms YangMills.range_cgMapGen_le_weights

/-! The weight projections of the graded piece -/
#print axioms YangMills.weightProj
#print axioms YangMills.weightProj_apply_basis
#print axioms YangMills.tensorH_weightProj
#print axioms YangMills.weightProj_idem
#print axioms YangMills.sum_weightProj
#print axioms YangMills.weightProj_eq_self_of_eigen
#print axioms YangMills.eigen_of_weightProj_eq_self
#print axioms YangMills.weightProj_topVec
#print axioms YangMills.finrank_range_weightProj
#print axioms YangMills.weightProj_tensorF_pow_topVec

/-! Completeness of the Clebsch–Gordan decomposition -/
#print axioms YangMills.weightProj_eq_zero_of_eigen_of_ne
#print axioms YangMills.weightProj_cgMapGen_of_lt
#print axioms YangMills.disjoint_range_cgMapGen_iSup
#print axioms YangMills.finrank_iSup_range_cgMapGen
#print axioms YangMills.tensorPiece_eq_iSup_range_cgMapGen
#print axioms YangMills.cgMapSum
#print axioms YangMills.cgMapSum_apply
#print axioms YangMills.cgMapSum_injective
#print axioms YangMills.range_cgMapSum

/-! The Casimir floor at every level: rank 2 (`Sp(2)`, `G₂`), rank 3 (`Sp(3)`, `SO(7)`),
and rank 4 (`F₄`, `SU(4)`) -/
#print axioms YangMills.sp2_floor_all
#print axioms YangMills.g2_floor_all
#print axioms YangMills.sp2_floor_growth
#print axioms YangMills.g2_floor_growth
#print axioms YangMills.sp3_floor_all
#print axioms YangMills.so7_floor_growth
#print axioms YangMills.sp3_floor_growth
#print axioms YangMills.f4_floor_all
#print axioms YangMills.su4_floor_growth
#print axioms YangMills.su4_floor_sn
#print axioms YangMills.f4_floor_growth

/-! The animals of the dressing transformation: boundary, toggle, anchor count -/
#print axioms YangMills.Animal
#print axioms YangMills.animalInc
#print axioms YangMills.animalMask
#print axioms YangMills.toggleAnimal
#print axioms YangMills.animalMask_singleton
#print axioms YangMills.toggleAnimal_singleton
#print axioms YangMills.animalInc_union
#print axioms YangMills.animalMask_symmDiff
#print axioms YangMills.animalMask_union
#print axioms YangMills.toggleAnimal_symmDiff_comp
#print axioms YangMills.toggleAnimal_comp
#print axioms YangMills.toggleAnimal_involutive
#print axioms YangMills.toggleAnimal_comm
#print axioms YangMills.animalMask_isMask
#print axioms YangMills.card_animalMask_le
#print axioms YangMills.steps_eq_toggleAnimal
#print axioms YangMills.isMask_toggleAnimal
#print axioms YangMills.card_eq_one_iff

/-! The toggle algebra of the dressing: the excitation space, `τ_γ`, and its linear form -/
#print axioms YangMills.Exc
#print axioms YangMills.vac
#print axioms YangMills.excSupport
#print axioms YangMills.toggleAt
#print axioms YangMills.tau
#print axioms YangMills.ind
#print axioms YangMills.tau_vac
#print axioms YangMills.ind_injective
#print axioms YangMills.tau_vac_eq_iff
#print axioms YangMills.toggleAt_eq_tau
#print axioms YangMills.tau_comp
#print axioms YangMills.tau_union_of_disjoint
#print axioms YangMills.tau_involutive
#print axioms YangMills.toggleAt_involutive
#print axioms YangMills.tau_apply_of_notMem
#print axioms YangMills.excSupport_tau
#print axioms YangMills.tau_comm_of_disjoint
#print axioms YangMills.tauLin
#print axioms YangMills.tauLin_apply
#print axioms YangMills.tauLin_basis_vac
#print axioms YangMills.tauLin_comm_of_disjoint
#print axioms YangMills.tauLin_mul_self

/-! The dressing equation as a formal power series: the expansion of `e^{-D} H e^{D}` and the recursion -/
#print axioms YangMills.hamSer
#print axioms YangMills.expSer
#print axioms YangMills.conjSer
#print axioms YangMills.expSer_coeff_zero
#print axioms YangMills.expSer_coeff_eq_of_coeff_eq
#print axioms YangMills.conjSer_coeff_zero
#print axioms YangMills.resTerm
#print axioms YangMills.conjSer_coeff_succ
#print axioms YangMills.resTerm_congr
#print axioms YangMills.DressingEq
#print axioms YangMills.recursion
#print axioms YangMills.recursion'
#print axioms YangMills.recursion_E
#print axioms YangMills.recursion_D
