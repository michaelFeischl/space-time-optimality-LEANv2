module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialCoeffEvalLinear
import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialCoeffProductInternal

/-! On a physical triangle the tensor polynomial space has bounded temporal
degree and coefficients in the actual spatial polynomial range. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

variable (B : TwoDimNVBTriangle) (p d : ℕ) (a b : ℝ)
local notation "H" => Lp ℝ 2 (volume.restrict B.triangle.closedInterior)
local notation "μ" => volume.restrict (Ioo a b)

/-- The physical range of degree-`d` time polynomials with cellwise
spatial coefficients of total degree at most `p`. -/
noncomputable def prismPolynomialSpace : Submodule ℝ (Lp H 2 μ) :=
  let S := (B.searchPolynomialMapInternal p).range
  let coeff : (Fin (d+1) → S) →ₗ[ℝ] (Fin (d+1) → H) :=
    LinearMap.pi fun i => S.subtype.comp (LinearMap.proj i)
  ((heatHilbertSlabPolynomialCoeffEvalLinear_internal d a b).comp coeff).range

theorem prism_finite : FiniteDimensional ℝ (B.prismPolynomialSpace p d a b) := by
  unfold prismPolynomialSpace
  infer_instance

/-- Squared local data oscillation before multiplication by the outgoing
area, computed with the genuine orthogonal tensor polynomial projection. -/
noncomputable def prismDataErrorSq (g : Lp H 2 μ) : ℝ := by
  let S := B.prismPolynomialSpace p d a b
  let := B.prism_finite p d a b
  let : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  exact ‖g - S.starProjection g‖^2

/-- The spatial-only cell error is bounded by the error of the tensor
projector on the same load. -/
theorem spatialProjection_error_le_prismDataErrorSq (g : Lp H 2 μ) :
    (∫ t in Ioo a b, ‖g t - B.searchValueProjectorInternal p (g t)‖^2) ≤
      B.prismDataErrorSq p d a b g := by
  let S := (B.searchPolynomialMapInternal p).range
  let Z := B.prismPolynomialSpace p d a b
  let := B.prism_finite p d a b
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  let w := Z.starProjection g
  obtain ⟨c, hc⟩ := Z.starProjection_apply_mem g
  let P := heatTemporalPolynomial_ofCoeffs d (fun i => (c i).val)
  have hw : ∀ᵐ t ∂μ, w t ∈ S := by
    have hclass : heatHilbertSlabPolynomialEvalLp_internal d a b (fun i => (c i).val) = w := hc
    rw [← hclass]
    filter_upwards [(heatTemporalPolynomial_eval_memLp_internal P a b).coeFn_toLp] with t ht
    change heatHilbertSlabPolynomialEvalLp_internal d a b (fun i => (c i).val) t = PolynomialModule.eval t P at ht
    rw [ht]
    dsimp only [P]
    rw [heatTemporalPolynomial_ofCoeffs_eval]
    exact S.sum_mem fun i _ => S.smul_mem _ (c i).property
  let r := g - (B.searchValueProjectorInternal p).compLp g
  have hr : ⇑r =ᵐ[μ] fun t => g t - B.searchValueProjectorInternal p (g t) := by
    filter_upwards [Lp.coeFn_sub g ((B.searchValueProjectorInternal p).compLp g),
      (B.searchValueProjectorInternal p).coeFn_compLp g] with t hs hp
    exact hs.trans (congrArg (g t - ·) hp)
  have hn : ‖r‖ ≤ ‖g-w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hr, Lp.coeFn_sub g w, hw] with t h₁ h₂ ht
    rw [h₁,h₂]
    change ‖g t - S.starProjection (g t)‖ ≤ ‖g t - w t‖
    rw [← dist_eq_norm, ← dist_eq_norm, S.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem ht
  have hi : (∫ t in Ioo a b, ‖g t - B.searchValueProjectorInternal p (g t)‖^2) = ‖r‖^2 := by
    rw [← real_inner_self_eq_norm_sq r,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with t ht
    exact (congrArg (fun x : H => ‖x‖^2) ht.symm).trans (real_inner_self_eq_norm_sq (r t)).symm
  rw [hi]
  exact pow_le_pow_left₀ (norm_nonneg _) hn 2

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
