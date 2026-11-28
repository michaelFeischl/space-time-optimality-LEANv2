module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleMassInternal

/-! Exact endpoint values, polynomial degree and physical L² bounds of
the interval residual test and its derivative. -/

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem SpatialInterval.cellBubble_range_internal (c : SpatialInterval) (x : ℝ) (hx : x∈Icc c.left c.right) :
    c.cellBubblePolynomialInternal.eval x∈Icc (0:ℝ) 1 := by
  let h := c.right-c.left
  have hh := sub_pos.mpr c.left_lt_right
  rw [c.cellBubble_eval_internal]
  have h₁ : 0≤(x-c.left)/h := div_nonneg (sub_nonneg.mpr hx.1) hh.le
  have h₂ : 0≤(c.right-x)/h := div_nonneg (sub_nonneg.mpr hx.2) hh.le
  have h₃ : (x-c.left)/h≤1 := (div_le_one hh).mpr (sub_le_sub_right hx.2 _)
  have h₄ : (c.right-x)/h≤1 := (div_le_one hh).mpr (sub_le_sub_left hx.1 _)
  exact ⟨mul_nonneg h₁ h₂,(mul_le_mul_of_nonneg_left h₄ h₁).trans ((mul_one _).le.trans h₃)⟩

/-- The tested volume residual is an actual polynomial with two zero
endpoint values. The cost of its H¹ derivative has the correct physical
inverse length, and its value costs at most the polynomial L² mass. -/
theorem SpatialInterval.cellBubble_testBounds_internal (c : SpatialInterval) (p : ℕ) (q : ℝ[X]) (hq : q.natDegree≤p) :
    let v := c.cellBubblePolynomialInternal*q
    (v.eval c.left=0 ∧ v.eval c.right=0) ∧ v.natDegree≤p+2 ∧
      (∫ x in c.left..c.right,(v.eval x)^2)≤∫ x in c.left..c.right,(q.eval x)^2 ∧
      (c.right-c.left)^2*(∫ x in c.left..c.right,(v.derivative.eval x)^2)≤
        heatTemporalInverseSquaredConstantInternal (p+2)*(∫ x in c.left..c.right,(q.eval x)^2) := by
  intro v
  have hb : c.cellBubblePolynomialInternal.natDegree≤2 := by
    unfold cellBubblePolynomialInternal
    have h₁ := (natDegree_X_sub_C_le c.left (R:=ℝ))
    have h₂ : (C c.right-X).natDegree≤1 := (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    have hzero : (C ((c.right-c.left)⁻¹^2)).natDegree≤0 := by simp
    have hg := natDegree_mul_le_of_le hzero h₁
    exact (natDegree_mul_le_of_le hg h₂).trans (by norm_num)
  have hv : v.natDegree≤p+2 := (natDegree_mul_le_of_le hb hq).trans_eq (Nat.add_comm 2 p)
  have hqL : (∫ x in c.left..c.right,(v.eval x)^2)≤∫ x in c.left..c.right,(q.eval x)^2 := by
    apply intervalIntegral.integral_mono_on c.left_lt_right.le ((v.continuous.pow 2).intervalIntegrable _ _) ((q.continuous.pow 2).intervalIntegrable _ _)
    intro x hx
    have hr := c.cellBubble_range_internal x hx
    change ((c.cellBubblePolynomialInternal*q).eval x)^2≤_
    rw [eval_mul,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hr.1 hr.2)
  refine ⟨⟨?_,?_⟩,hv,hqL,?_⟩
  · simp [v,eval_mul,c.cellBubble_eval_internal]
  · simp [v,eval_mul,c.cellBubble_eval_internal]
  · have hi := c.polynomial_derivative_sq_integral_le_cell_energy (p+2) v hv
    rw [c.polynomial_sq_integral_closedCell_eq_interval,c.polynomial_sq_integral_closedCell_eq_interval] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left hqL (heatTemporalInverseSquaredConstantInternal_pos _).le)

end SpaceTimeOptimality.Optimality
