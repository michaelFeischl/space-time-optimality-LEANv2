module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeTraceExistenceInternal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

public section

open TopologicalSpace MeasureTheory
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- Symmetry identifies the energy pairing with evaluation of the actual
`V*`-valued pivoted derivative. -/
theorem heatSmoothValue_pivot_pairing_symm
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (v dv : SpatialH10 n Ω) :
    (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) v)) dv =
    (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) dv)) v := by
  rw [spatialGelfandPivotCLMInternal_apply_apply,
    spatialGelfandPivotCLMInternal_apply_apply]
  rw [← spatialH10ValueContinuousInternal_apply n Ω v,
    ← spatialH10ValueContinuousInternal_apply n Ω dv]
  exact real_inner_comm _ _

/-- The fundamental-theorem energy identity for a genuinely smooth `V`-valued
time function. The dual pairing uses the proved `V → H → V*` pivot. -/
theorem heatSmoothValue_energy_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u) (t : ℝ) :
    ∫ s in (0 : ℝ)..t,
        2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
          spatialGelfandPivotCLMInternal n Ω
            ((spatialH10ValueContinuousInternal n Ω) (u s))) (deriv u s) =
      ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 -
        ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 := by
  let L := spatialH10ValueContinuousInternal n Ω
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun r => ‖L (u r)‖ ^ 2)
        (2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
          spatialGelfandPivotCLMInternal n Ω (L (u s))) (deriv u s)) s := by
    intro s
    exact heatSmoothValue_energy_hasDerivAt n Ω u (deriv u s) s
      ((hu.differentiable_one s).hasDerivAt)
  have hcont : Continuous (fun s : ℝ =>
      2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
        spatialGelfandPivotCLMInternal n Ω (L (u s))) (deriv u s)) := by
    fun_prop (disch := assumption)
  simpa only [L] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := t) (f := fun r => ‖L (u r)‖ ^ 2)
      (f' := fun s => 2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
        spatialGelfandPivotCLMInternal n Ω (L (u s))) (deriv u s))
      (fun s _ => hderiv s) (hcont.intervalIntegrable 0 t))

/-- The same smooth energy identity with its derivative in the genuine dual
`V*`; this is the form needed before Cauchy–Schwarz in time. -/
theorem heatSmoothValue_energy_integral_dual
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u) (t : ℝ) :
    ∫ s in (0 : ℝ)..t,
        2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
          spatialGelfandPivotCLMInternal n Ω
            ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) (u s) =
      ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 -
        ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 := by
  calc
    _ = ∫ s in (0 : ℝ)..t,
        2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
          spatialGelfandPivotCLMInternal n Ω
            ((spatialH10ValueContinuousInternal n Ω) (u s))) (deriv u s) := by
          congr 1
          funext s
          exact congrArg (2 * ·)
            (heatSmoothValue_pivot_pairing_symm n Ω (u s) (deriv u s)).symm
    _ = _ := heatSmoothValue_energy_integral n Ω u hu t

/-- An integrated smooth-case energy bound on every initial subinterval.
The integrand is the actual `V*` derivative paired with the `V` value. -/
theorem heatSmoothValue_energy_le_integral_abs
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 ≤
      ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 +
        ∫ s in (0 : ℝ)..t,
          |2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
            spatialGelfandPivotCLMInternal n Ω
              ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) (u s)| := by
  let g : ℝ → ℝ := fun s =>
    2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) (u s)
  have hg : Continuous g := by
    dsimp [g]
    fun_prop (disch := assumption)
  have hmono : (∫ s in (0 : ℝ)..t, g s) ≤
      ∫ s in (0 : ℝ)..t, |g s| :=
    intervalIntegral.integral_mono ht (hg.intervalIntegrable 0 t)
      (hg.abs.intervalIntegrable 0 t) (fun s => le_abs_self (g s))
  have hid : (∫ s in (0 : ℝ)..t, g s) =
      ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 -
      ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 :=
    heatSmoothValue_energy_integral_dual n Ω u hu t
  dsimp [g] at hmono
  linarith

end SpaceTimeOptimality.Optimality
