module
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
open TopologicalSpace MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

theorem heatTimeL2V_gradient_norm_sq_integral_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) :
    ‖(show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) from u)‖ ^ (2 : ℕ) =
      ∫ t : ℝ,
        ‖(show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from u) t
          |>.gradient n Ω‖ ^ (2 : ℕ)
        ∂(volume.restrict (Ioo 0 tEnd.val)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 tEnd.val)
  let f : Lp (SpatialH10 n Ω) 2 μ := u
  change ‖f‖ ^ (2 : ℕ) = ∫ t : ℝ, ‖(f t).gradient n Ω‖ ^ (2 : ℕ) ∂μ
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  congr 1
  funext t
  rw [real_inner_self_eq_norm_sq]
  congr 1

end SpaceTimeOptimality.Optimality
