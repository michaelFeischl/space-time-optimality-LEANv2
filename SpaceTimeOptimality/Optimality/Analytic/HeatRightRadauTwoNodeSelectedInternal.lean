module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauTimeSlabTwoNodeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalSpanInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrderedRootsUniqueInternal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem selected_two_interior : (heatRightRadauUnitRule_internal 0).1 =
    (fun _ : Fin 1 => (1 / 3 : ℝ)) := by
  let p := heatRightRadauOrthogonalPolynomial_internal 0
  have hp : p.natDegree = 1 := heatRightRadauOrthogonalPolynomial_degree_internal 0
  let q : ℝ[X] := (1 - X) * p
  have hq : q.natDegree ≤ 2 := by
    apply Polynomial.natDegree_mul_le.trans
    have hlin : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    omega
  have hz := heatRightRadauOrthogonalPolynomial_test_internal 0 (1 : ℝ[X]) (by simp)
  have hzero : (∫ t in (0 : ℝ)..1, q.eval t) = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simpa only [q, p, eval_mul, eval_sub, eval_one, eval_X, mul_one] using hz
  let R := heatRightRadauTwoNode_internal 0 1 zero_lt_one
  have hexact := R.quadrature_exact q (by simpa using hq)
  rw [hzero] at hexact
  norm_num [R, heatRightRadauTwoNode_internal, Fin.sum_univ_two, q] at hexact
  have hr : p.eval (1 / 3 : ℝ) = 0 := by
    norm_num at hexact ⊢
    linarith
  obtain ⟨hmono, hroots, _⟩ :=
    (heatRightRadau_unit_rule_iff 0 (heatRightRadauUnitRule_internal 0)).mp rfl
  refine heatRightRadauOrderedInteriorRoots_unique_internal 0 _ _ hmono ?_ hroots ?_
  · intro a b hab
    exact False.elim (by have := a.isLt; have := b.isLt; change a.val < b.val at hab; omega)
  · intro l
    exact ⟨by norm_num, by norm_num, hr⟩

/-- For k=2 the fully proved positive quadrature rule on every physical
slab takes its stages at the installed collocation nodes. -/
theorem TimePartition.rightRadauTwoNode_eq_selected
    {tEnd : {t : ℝ // 0 < t}} (T : TimePartition tEnd) (i : Fin T.slabCount) :
    (T.rightRadauTwoNode_internal i).node = T.rightRadauNode i 0 := by
  funext l
  fin_cases l <;> simp [TimePartition.rightRadauTwoNode_internal, heatRightRadauTwoNode_internal,
    TimePartition.rightRadauNode, selected_two_interior, Fin.snoc] <;> ring

end SpaceTimeOptimality.Optimality
