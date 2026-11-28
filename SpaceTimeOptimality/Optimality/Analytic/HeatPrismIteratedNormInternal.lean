module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell
public import SpaceTimeOptimality.Optimality.Analytic.SpatialLpInstances
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-! The squared norm of a physical time/space Bochner L² prism class is its
iterated integral, and Fubini identifies it with the product integral whenever
a jointly measurable product representative has the prescribed slices. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual nested Bochner `L²` squared norm on a physical one-dimensional
prism is the iterated integral of squared spatial values. Both measures are
restricted Lebesgue measures; the time interval is half-open. -/
theorem oneDimPrismNestedL2_norm_sq_internal
    (a b : ℝ) (T : SpatialInterval)
    (F : Lp (Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) 2
      (volume.restrict (Ioc a b))) :
    ‖F‖ ^ 2 =
      ∫ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin 1), ‖(F t : Lp ℝ 2
        (volume.restrict T.oneDimClosedCell)) x‖ ^ 2
        ∂(volume.restrict T.oneDimClosedCell)
        ∂(volume.restrict (Ioc a b)) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict T.oneDimClosedCell
  calc
    ‖F‖ ^ 2 = inner ℝ F F := (real_inner_self_eq_norm_sq F).symm
    _ = ∫ t : ℝ, inner ℝ (F t) (F t) ∂μ := rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [] with x
      exact real_inner_self_eq_norm_sq ((F t : Lp ℝ 2 ν) x)

/-- If a genuine product-measurable `L²` representative has the same spatial
`L²` slices as the nested prism class, the nested norm is exactly the source
product-prism squared norm. This states the required Fubini compatibility
without choosing point values from an arbitrary `Lp` class. -/
theorem oneDimPrismNestedL2_norm_sq_eq_product_internal
    (a b : ℝ) (T : SpatialInterval)
    (F : Lp (Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) 2
      (volume.restrict (Ioc a b)))
    (f : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioc a b)).prod
      (volume.restrict T.oneDimClosedCell)))
    (hslice : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ∀ᵐ x ∂(volume.restrict T.oneDimClosedCell),
        (F t : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) x = f (t, x)) :
    ‖F‖ ^ 2 =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin 1), ‖f z‖ ^ 2
        ∂((volume.restrict (Ioc a b)).prod
          (volume.restrict T.oneDimClosedCell)) := by
  rw [oneDimPrismNestedL2_norm_sq_internal a b T F]
  have hiter :
      (∫ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin 1),
        ‖(F t : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) x‖ ^ 2
        ∂(volume.restrict T.oneDimClosedCell)
        ∂(volume.restrict (Ioc a b))) =
      ∫ t : ℝ, ∫ x : EuclideanSpace ℝ (Fin 1), ‖f (t, x)‖ ^ 2
        ∂(volume.restrict T.oneDimClosedCell)
        ∂(volume.restrict (Ioc a b)) := by
    apply integral_congr_ae
    filter_upwards [hslice] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  rw [hiter]
  exact (integral_prod (fun z => ‖f z‖ ^ 2)
    (hf.integrable_norm_pow (by norm_num))).symm

end SpaceTimeOptimality.Optimality
