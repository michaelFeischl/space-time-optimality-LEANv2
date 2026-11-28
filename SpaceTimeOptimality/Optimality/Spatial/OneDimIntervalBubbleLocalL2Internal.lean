module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleInverseInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Local physical scalar L² classes for the volume polynomial and
its residual test, with exact integral and derivative bounds. -/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable (c : SpatialInterval)
local notation "L" => Lp ℝ 2 (volume.restrict (Ioo c.left c.right))

/-- Polynomial restricted in the same real coordinate as the physical leaf. -/
noncomputable def SpatialInterval.cellScalarPolynomialLpInternal (q : ℝ[X]) : L :=
  let h : MemLp q.eval 2 (volume.restrict (Ioo c.left c.right)) :=
    (memLp_two_iff_integrable_sq q.continuous.aestronglyMeasurable).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le c.left_lt_right.le).mp
        ((q.continuous.pow 2).intervalIntegrable c.left c.right)).mono_set Ioo_subset_Ioc_self)
  h.toLp q.eval

theorem SpatialInterval.cellScalarPolynomialLp_ae_internal (q : ℝ[X]) :
    ⇑(c.cellScalarPolynomialLpInternal q)=ᵐ[volume.restrict (Ioo c.left c.right)] q.eval := by
  unfold SpatialInterval.cellScalarPolynomialLpInternal
  exact MemLp.coeFn_toLp _

theorem SpatialInterval.cellScalarPolynomialLp_normSq_internal (q : ℝ[X]) :
    ‖c.cellScalarPolynomialLpInternal q‖^2=∫ x in c.left..c.right,(q.eval x)^2 := by
  rw [intervalIntegral.integral_of_le c.left_lt_right.le,integral_Ioc_eq_integral_Ioo,
    ← heatLoadSlab_norm_sq_integral_internal]
  exact integral_congr_ae ((c.cellScalarPolynomialLp_ae_internal q).mono fun t ht => by dsimp only; rw [ht,Real.norm_eq_abs,sq_abs])

theorem SpatialInterval.cellScalarInner_eq_internal (f g : L) :
    ⟪f,g⟫_ℝ=∫ x in c.left..c.right,(f x:ℝ)*g x := by
  rw [L2.inner_def,intervalIntegral.integral_of_le c.left_lt_right.le,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; rw [Real.inner_apply,mul_comm])

theorem SpatialInterval.cellScalarPolyInner_eq_internal (f : L) (q : ℝ[X]) :
    ⟪f,c.cellScalarPolynomialLpInternal q⟫_ℝ=∫ x in c.left..c.right,(f x:ℝ)*q.eval x := by
  rw [c.cellScalarInner_eq_internal,intervalIntegral.integral_of_le c.left_lt_right.le,intervalIntegral.integral_of_le c.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae ((c.cellScalarPolynomialLp_ae_internal q).mono fun t ht => congrArg (f t * ·) ht)

/-- Weighted polynomial mass and value/derivative costs of the same
physical bubble, directly in the scalar L² space on the element. -/
theorem SpatialInterval.cellBubble_hilbertBounds_internal (p : ℕ) (q : ℝ[X]) (hq : q.natDegree≤p) :
    let W := c.cellScalarPolynomialLpInternal q
    let v := c.cellBubblePolynomialInternal*q
    let V₁ := c.cellScalarPolynomialLpInternal v
    let V₂ := c.cellScalarPolynomialLpInternal v.derivative
    oneDimBubbleMassConstantInternal p*‖W‖^2≤⟪W,V₁⟫_ℝ ∧ ‖V₁‖≤‖W‖ ∧
      (c.right-c.left)*‖V₂‖≤Real.sqrt (heatTemporalInverseSquaredConstantInternal (p+2))*‖W‖ := by
  intro W v V₁ V₂
  obtain ⟨_,_,hv,hd⟩ := c.cellBubble_testBounds_internal p q hq
  refine ⟨?_,?_,?_⟩
  · rw [c.cellScalarPolynomialLp_normSq_internal,c.cellScalarPolyInner_eq_internal]
    apply (c.cellBubble_mass_internal p q hq).trans_eq
    rw [intervalIntegral.integral_of_le c.left_lt_right.le,intervalIntegral.integral_of_le c.left_lt_right.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [c.cellScalarPolynomialLp_ae_internal q] with t ht
    change _=(c.cellScalarPolynomialLpInternal q t:ℝ)*(c.cellBubblePolynomialInternal*q).eval t
    rw [ht,eval_mul]
    ring
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [c.cellScalarPolynomialLp_normSq_internal,c.cellScalarPolynomialLp_normSq_internal]
    exact hv
  · apply (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr c.left_lt_right.le) (norm_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (heatTemporalInverseSquaredConstantInternal_pos _).le,
      c.cellScalarPolynomialLp_normSq_internal,c.cellScalarPolynomialLp_normSq_internal]
    exact hd

end SpaceTimeOptimality.Optimality
