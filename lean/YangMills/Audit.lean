import YangMills.Basic
import YangMills.Dressing
import YangMills.Grading
import YangMills.SUn
import YangMills.Simple
import YangMills.Cut

/-!
# YangMills.Audit

Axiom audit of every certified declaration of the Lean companion of
*The Tensor Geometry of Yang–Mills*.
-/

#print axioms YangMills.plaqLinks_isMask
#print axioms YangMills.even_incidence_symmDiff
#print axioms YangMills.isMask_toggle
#print axioms YangMills.plaqLinks_card
#print axioms YangMills.invariant_graph

/-! The grading and the `SU(n)` Casimir -/
#print axioms YangMills.reach_le
#print axioms YangMills.reach_zero_le
#print axioms YangMills.reach_trans
#print axioms YangMills.level_eq_firstRow
#print axioms YangMills.casimir2_sl2
#print axioms YangMills.su2_ramp
#print axioms YangMills.su2_ramp_sum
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
#print axioms YangMills.g2_casimir
#print axioms YangMills.g2_floor_one
#print axioms YangMills.g2_floor_two
#print axioms YangMills.g2_floor_three
#print axioms YangMills.g2_floor_four
