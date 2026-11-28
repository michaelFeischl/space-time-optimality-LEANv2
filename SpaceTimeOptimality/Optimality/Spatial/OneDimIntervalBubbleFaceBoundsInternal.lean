module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleFaceTestInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleLocalL2Internal

/-! Physical L² norms of both branches of the one-dimensional face
extension used to test the signed jump. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- On either cell the squared value norm is at most h m² and the
squared derivative norm is exactly m²/h with its own cell width. -/
theorem SpatialInterval.faceHatBranch_norms_internal (c : SpatialInterval) (m : ℝ) (left : Bool) :
    let h := c.right-c.left
    let q := c.faceHatBranchPolynomialInternal m left
    ‖c.cellScalarPolynomialLpInternal q‖≤Real.sqrt h*|m| ∧
      Real.sqrt h*‖c.cellScalarPolynomialLpInternal q.derivative‖=|m| := by
  intro h q
  have hh : 0<h := sub_pos.mpr c.left_lt_right
  have val (t : ℝ) (ht : t∈Icc c.left c.right) : (q.eval t)^2≤m^2 := by
    have hc : ∀ x : ℝ,0≤x → x≤h → (m/h*x)^2≤m^2 := by
      intro x hx hhx
      have hd : 0≤x/h := div_nonneg hx hh.le
      have h₁ := (div_le_one hh).mpr hhx
      rw [div_mul_eq_mul_div,mul_div_assoc,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hd h₁)
    cases left
    · exact (show q.eval t=m/h*(c.right-t) by simp [q,SpatialInterval.faceHatBranchPolynomialInternal,h]).symm ▸ hc _ (sub_nonneg.mpr ht.2) (sub_le_sub_left ht.1 _)
    · exact (show q.eval t=m/h*(t-c.left) by simp [q,SpatialInterval.faceHatBranchPolynomialInternal,h]).symm ▸ hc _ (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _)
  have der (t : ℝ) : (q.derivative.eval t)^2=(m/h)^2 := by
    cases left <;> simp [q,SpatialInterval.faceHatBranchPolynomialInternal,h,Polynomial.derivative_mul] <;> ring
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))).mp
    rw [c.cellScalarPolynomialLp_normSq_internal,mul_pow,Real.sq_sqrt hh.le,sq_abs]
    have hu := intervalIntegral.integral_mono_on (μ:=volume) (f:=fun t => (q.eval t)^2) (g:=fun _ => m^2) c.left_lt_right.le
      ((q.continuous.pow 2).intervalIntegrable _ _) intervalIntegrable_const val
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hu
  · apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (abs_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hh.le,c.cellScalarPolynomialLp_normSq_internal,sq_abs]
    simp_rw [der]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    change h*(h*(m/h)^2)=m^2
    field_simp

end SpaceTimeOptimality.Optimality
