module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSmoothEnergyOscillationInternal
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Smooth heat energy at zero from source-interval L² classes

The norms here use `volume.restrict (Ioo 0 T)`. This is the restricted-time
version of the smooth estimate used in the H-trace construction. It makes no
claim about the trace of an arbitrary weak-time graph element.
-/

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval ENNReal

namespace SpaceTimeOptimality.Optimality

/-- On a nonnegative time interval, the genuine restricted `L²` norm squared
is the interval integral of the squared pointwise norm. -/
theorem heatRestrictedTimeL2_norm_sq_eq_interval_internal
    {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (T : ℝ) (hT : 0 ≤ T)
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) :
    ‖hu.toLp u‖ ^ (2 : ℕ) =
      ∫ t in (0 : ℝ)..T, ‖u t‖ ^ (2 : ℕ) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hnonneg : 0 ≤ ∫ t : ℝ, ‖u t‖ ^ (2 : ℕ) ∂μ :=
    integral_nonneg (fun _ => by positivity)
  have hnorm : ‖hu.toLp u‖ =
      Real.sqrt (∫ t : ℝ, ‖u t‖ ^ (2 : ℕ) ∂μ) := by
    rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [μ, Real.sqrt_eq_rpow, ENNReal.toReal_ofReal,
      Real.rpow_nonneg hnonneg]
  rw [hnorm, Real.sq_sqrt hnonneg]
  simp only [μ, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo]

/-- The initial H energy of a smooth pivot-compatible time function is
bounded by its two actual `L²` classes on the source interval `(0,T)`. -/
theorem heatSmoothValue_energy_zero_restrictedL2_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T : ℝ) (hT : 0 < T)
    (hU : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hD : MemLp (fun s =>
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s)))
      2 (volume.restrict (Ioo 0 T))) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ (2 : ℕ) ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) *
        ‖hU.toLp u‖ ^ (2 : ℕ)) / T +
      (‖hD.toLp (fun s =>
        spatialGelfandPivotCLMInternal n Ω
          ((spatialH10ValueContinuousInternal n Ω) (deriv u s)))‖ ^ (2 : ℕ) +
        ‖hU.toLp u‖ ^ (2 : ℕ)) := by
  let d : ℝ → SpatialH10Dual n Ω := fun s =>
    spatialGelfandPivotCLMInternal n Ω
      ((spatialH10ValueContinuousInternal n Ω) (deriv u s))
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hUeq := heatRestrictedTimeL2_norm_sq_eq_interval_internal u T hT.le hU
  have hDeq := heatRestrictedTimeL2_norm_sq_eq_interval_internal d T hT.le hD
  have hUi : Integrable (fun s : ℝ => ‖u s‖ ^ (2 : ℕ)) μ :=
    hU.integrable_norm_pow (by decide)
  have hDi : Integrable (fun s : ℝ => ‖d s‖ ^ (2 : ℕ)) μ :=
    hD.integrable_norm_pow (by decide)
  have hE := heatSmoothValue_energy_uniform_initial_free n Ω u hu T 0 hT
    ⟨le_refl _, hT.le⟩
  simp only [intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo] at hE hUeq hDeq
  rw [integral_add hDi hUi] at hE
  rw [← hUeq, ← hDeq] at hE
  simpa only [d] using hE

end SpaceTimeOptimality.Optimality
