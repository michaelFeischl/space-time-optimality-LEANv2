module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointProjectionFinalChildInternal

/-! The parental and final-child weighted endpoint estimates for both
volume residuals and face jumps. Weights already include their spatial powers. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- The physical raw-plus-complement expression splits into individually
nonnegative projected energies, with the fine and reduced scales respectively. -/
theorem heatEndpoint_weighted_split_internal {a b : ℝ} (hab : a < b) (k : ℕ) (h H : ℝ)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let E := heatEndpointComplementProjection Z a b hab k
    h * ‖g‖^2 + (H-h) * ‖E g‖^2 = h * ‖g-E g‖^2 + H*‖E g‖^2 := by
  intro E
  let S := (heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ
  have hdec := S.norm_sq_eq_add_norm_sq_starProjection g
  rw [S.starProjection_orthogonal_val g] at hdec
  change ‖g‖^2 = ‖E g‖^2 + ‖g-E g‖^2 at hdec
  rw [hdec]
  ring

/-- Enlarging either of the two spatial weights enlarges the same-slab
weighted residual. -/
theorem heatEndpoint_weighted_mono_internal {a b : ℝ} (hab : a < b) (k : ℕ)
    {u U h H : ℝ} (hu : u ≤ h) (hU : U ≤ H) (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let E := heatEndpointComplementProjection Z a b hab k
    u*‖g‖^2 + (U-u)*‖E g‖^2 ≤ h*‖g‖^2 + (H-h)*‖E g‖^2 := by
  intro E
  rw [heatEndpoint_weighted_split_internal hab k u U,heatEndpoint_weighted_split_internal hab k h H]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (mul_le_mul_of_nonneg_right hU (sq_nonneg _))

/-- At a new interior time endpoint both spatial scales use the old fine
scale, so the child contribution is bounded by its raw residual energy. -/
theorem heatEndpoint_weighted_interior_le_internal {a b : ℝ} (hab : a < b) (k : ℕ)
    {u U h : ℝ} (hu : u ≤ h) (hU : U ≤ h) (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let E := heatEndpointComplementProjection Z a b hab k
    u*‖g‖^2 + (U-u)*‖E g‖^2 ≤ h*‖g‖^2 := by
  simpa only [sub_self,zero_mul,add_zero] using heatEndpoint_weighted_mono_internal hab k hu hU g

/-- On the last child, the parent complement restricted to that child
controls the new complement. This applies to both powers of spatial length. -/
theorem heatEndpoint_weighted_finalChild_le_internal {a b c : ℝ} (hac : a ≤ c) (hcb : c < b) (k : ℕ)
    {u U h H : ℝ} (hu : u ≤ h) (hU : U ≤ H) (hh : h ≤ H)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let R := heatIocL2RestrictionInternal (Z := Z) hac (le_refl b)
    let E := heatEndpointComplementProjection Z a b (hac.trans_lt hcb) k
    let E' := heatEndpointComplementProjection Z c b hcb k
    u*‖R g‖^2 + (U-u)*‖E' (R g)‖^2 ≤ h*‖R g‖^2 + (H-h)*‖R (E g)‖^2 := by
  intro R E E'
  apply (heatEndpoint_weighted_mono_internal hcb k hu hU (R g)).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (heatEndpointComplementProjection_finalChild_internal hac hcb k g).2 2)
    (sub_nonneg.mpr hh))

end SpaceTimeOptimality.Optimality
