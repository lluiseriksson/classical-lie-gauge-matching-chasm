/-
  AuditAxioms.lean
  Verify that every theorem in ClassicalLieGaugeMatching.lean depends ONLY on
  standard Lean 4 core axioms (propext, Quot.sound, Classical.choice) and zero sorry.
-/
import ClassicalLieGaugeMatching

open ClassicalLieGaugeMatching

#print axioms chebU_at_two
#print axioms chebU_at_neg_two
#print axioms chebU_at_zero_even
#print axioms chebU_at_zero_odd
#print axioms cheb2T_eq_U_sub_U
#print axioms chebU_cassini
#print axioms chebU_add_formula
#print axioms chebU_sq_step
#print axioms usp_four_chebyshev_identity
#print axioms so_even_four_chebyshev_identity
#print axioms chebW_sq_step
#print axioms so_odd_four_chebyshev_identity
#print axioms chebV_sq_step
#print axioms o_odd_neg_four_chebyshev_identity
#print axioms sumSqU_ge_one
#print axioms sumSq2T_ge_two
#print axioms sumSqW_ge_one
#print axioms sumSqV_ge_one
#print axioms o_even_component_resurrection
#print axioms o_odd_component_resurrection
#print axioms su_never_real_rooted
#print axioms su_one_third_asymptotic_pinch
#print axioms su_real_root_landmarks
#print axioms su_odd_floor_decomposition
#print axioms k4_exact_cycle_excess
#print axioms k4_o2_neg_parity_split
#print axioms c4_o2_neg_strictly_positive
#print axioms k4_su2_and_so2_strictly_positive_sos
