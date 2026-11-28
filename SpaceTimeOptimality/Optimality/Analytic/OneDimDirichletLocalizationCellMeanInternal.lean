module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchCellPolynomialProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact

/-! Local mean preservation by the physical derivative-space projection. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Constants belong to the space of derivatives of degree-at-most-p
polynomials on any actual spatial interval, including p=1. -/
theorem SpatialInterval.searchGradientSpace_hasOne_internal (c : SpatialInterval) (p : {q : ℕ // 1 ≤ q}) :
    ∃ h ∈ (c.searchCellPolynomialMapInternal p.val true).range,
      ⇑h =ᵐ[volume.restrict c.oneDimClosedCell] fun _ => (1 : ℝ) := by
  have hx : (X : ℝ[X])∈degreeLT ℝ (p.val+1) := by
    rw [mem_degreeLT,degree_X]
    exact_mod_cast (Nat.lt_succ_of_le p.property)
  let q : degreeLT ℝ (p.val+1) := ⟨X,hx⟩
  refine ⟨_,⟨q,rfl⟩,?_⟩
  simpa only [q,Polynomial.deriv,derivative_X,eval_one] using c.searchCellPolynomialMapInternal_gradient_ae p.val q

/-- Orthogonality to the derivative of the coordinate function
preserves the exact integral on each individual leaf, with its physical
Lebesgue measure. This is the compatibility needed at the two endpoints. -/
theorem SpatialInterval.searchGradientProjector_integral_internal (c : SpatialInterval) (p : {q : ℕ // 1 ≤ q})
    (g : Lp ℝ 2 (volume.restrict c.oneDimClosedCell)) :
    (∫ y in c.oneDimClosedCell,c.searchCellProjectorInternal p.val true g y)=
      ∫ y in c.oneDimClosedCell,g y := by
  let D := c.searchCellProjectorInternal p.val true
  let μ := volume.restrict c.oneDimClosedCell
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr c.oneDimClosedCell_isCompact.measure_lt_top.ne
  obtain ⟨a,ha,hone⟩ := c.searchGradientSpace_hasOne_internal p
  have hzero := ((c.searchCellPolynomialMapInternal p.val true).range.mem_orthogonal (g-D g)).mp
    (c.searchCellProjectorInternal_spec p.val true g).2 a ha
  rw [L2.inner_def] at hzero
  have hint : (∫ y,(g y-D g y) ∂μ)=0 := by
    refine Eq.trans (integral_congr_ae ?_) hzero
    filter_upwards [hone,Lp.coeFn_sub g (D g)] with y h1 hs
    change g y - D g y = inner ℝ (a y) ((g-D g) y)
    rw [h1,hs]
    simp only [Real.inner_apply,mul_one,one_mul,Pi.sub_apply]
  have hLp (w : Lp ℝ 2 μ) : Integrable w μ :=
    memLp_one_iff_integrable.mp ((Lp.memLp w).mono_exponent (by norm_num : (1:ENNReal)≤2))
  rw [integral_sub (hLp g) (hLp (D g))] at hint
  exact (sub_eq_zero.mp hint).symm

end SpaceTimeOptimality.Optimality
