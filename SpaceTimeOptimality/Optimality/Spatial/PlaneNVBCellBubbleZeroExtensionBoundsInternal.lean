module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionTestInternal
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! The compact interior cutoffs converge pointwise together with their
classical gradients, with a uniform bound on both components. -/

public section

open Set Filter
open scoped Topology ContDiff

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem cellBubbleCompactApprox_eventually_internal (t : TwoDimNVBTriangle)
    (f : NVBPlane → ℝ) (x : NVBPlane) (hx : x ∈ interior t.triangle.closedInterior) :
    ∀ᶠ n : ℕ in atTop,
      t.cellBubbleCompactApproxInternal n f =ᶠ[𝓝 x] (fun y => t.cellBubbleInternal y * f y) := by
  have hp := t.cellBubble_pos_interior_internal x hx
  obtain ⟨N,hN⟩ := exists_nat_gt (2/t.cellBubbleInternal x)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNx : 2 < ((n:ℝ)+1)*t.cellBubbleInternal x := by
    have h := (div_lt_iff₀ hp).mp hN
    have hNn : (N:ℝ)≤n := by exact_mod_cast hn
    nlinarith
  have hlt : ∀ᶠ y in 𝓝 x, 2 < ((n:ℝ)+1)*t.cellBubbleInternal y :=
    (continuous_const.mul t.cellBubble_continuous_internal).continuousAt.eventually (lt_mem_nhds hNx)
  filter_upwards [(t.cellBubbleCompactApprox_local_internal n f x).1 hx,hlt] with y hy h
  rw [hy,planeNVBCellBubbleCutoff_id_internal n _ h.le]

theorem cellBubbleCompactApprox_uniform_internal (t : TwoDimNVBTriangle)
    (f : NVBPlane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧ ∀ n x,
      ‖t.cellBubbleCompactApproxInternal n f x‖≤A ∧
      ‖fderiv ℝ (t.cellBubbleCompactApproxInternal n f) x‖≤B := by
  obtain ⟨F,hF⟩ := t.triangle.isCompact_closedInterior.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨D,hD⟩ := t.triangle.isCompact_closedInterior.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨E,hE⟩ := t.triangle.isCompact_closedInterior.exists_bound_of_continuousOn
    (t.cellBubble_smooth_internal.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C,hC,hCut⟩ := planeNVBCellBubbleCutoff_derivative_internal
  let A := max 0 F
  let B := max 0 D + A*(C*max 0 E)
  have hA : 0≤A := le_max_left .. 
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨A,B,hA,hB,?_⟩
  intro n x
  by_cases hx : x∈interior t.triangle.closedInterior
  · have hK := interior_subset hx
    have hlocal := (t.cellBubbleCompactApprox_local_internal n f x).1 hx
    have hb := t.cellBubble_bounds_internal x hK
    have hc := planeNVBCellBubbleCutoff_bounds_internal n _ hb.1
    have hc' : ‖planeNVBCellBubbleCutoffInternal n (t.cellBubbleInternal x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg hc.1]
      exact hc.2.trans hb.2
    have hFx : ‖f x‖≤A := (hF x hK).trans (le_max_right ..)
    have db := (t.cellBubble_smooth_internal.differentiable (by simp) x).hasFDerivAt
    have dc := ((planeNVBCellBubbleCutoff_smooth_internal n).differentiable (by simp) (t.cellBubbleInternal x)).hasDerivAt
    have df := (hf.differentiable (by simp) x).hasFDerivAt
    have hdf := (dc.comp_hasFDerivAt x db).mul df
    constructor
    · rw [hlocal.eq_of_nhds,norm_mul]
      simpa using mul_le_mul hc' hFx (norm_nonneg _) zero_le_one
    · rw [hlocal.fderiv_eq]
      change ‖fderiv ℝ ((planeNVBCellBubbleCutoffInternal n ∘ t.cellBubbleInternal)*f) x‖ ≤ B
      rw [hdf.fderiv]
      apply (norm_add_le _ _).trans
      simp only [norm_smul,Function.comp_apply]
      exact add_le_add
        (by simpa using mul_le_mul hc' ((hD x hK).trans (le_max_right 0 D)) (norm_nonneg _) zero_le_one)
        (mul_le_mul hFx (mul_le_mul (hCut n _) ((hE x hK).trans (le_max_right 0 E))
          (norm_nonneg _) (by linarith)) (by positivity) hA)
  · have hlocal := (t.cellBubbleCompactApprox_local_internal n f x).2 hx
    rw [hlocal.eq_of_nhds,hlocal.fderiv_eq]
    simpa using And.intro hA hB

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
