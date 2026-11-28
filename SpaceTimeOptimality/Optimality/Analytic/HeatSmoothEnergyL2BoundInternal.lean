module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSmoothEnergyEstimateInternal
public import Mathlib.MeasureTheory.Integral.MeanInequalities

public section

open TopologicalSpace MeasureTheory
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- A continuous normed-space function belongs to every finite-exponent Lp
over a finite closed time interval, using the actual restricted volume measure. -/
theorem heatContinuous_memLp_restrict_Ioc_internal
    {E : Type*} [NormedAddCommGroup E] (f : ℝ → E)
    (hf : Continuous f) (T : ℝ) :
    MemLp f (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Set.Ioc 0 T)) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc.image hf).isBounded).subset_closedBall (0 : E)
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem₀ measurableSet_Ioc.nullMeasurableSet] with s hs
  have hmem : f s ∈ f '' Set.Icc 0 T := ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩
  exact mem_closedBall_zero_iff.mp (hC hmem)

/-- Interval Cauchy–Schwarz for continuous real functions, with the exact
restricted-volume L² integrals used by the heat model. -/
theorem heatContinuous_interval_cauchy_internal
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫ s in (0 : ℝ)..T, ‖f s‖ * ‖g s‖) ≤
      (∫ s in (0 : ℝ)..T, ‖f s‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ s in (0 : ℝ)..T, ‖g s‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  have h := integral_mul_norm_le_Lp_mul_Lq
    (μ := volume.restrict (Set.Ioc 0 T))
    (f := f) (g := g) Real.HolderConjugate.two_two
    (heatContinuous_memLp_restrict_Ioc_internal f hf T)
    (heatContinuous_memLp_restrict_Ioc_internal g hg T)
  simpa only [intervalIntegral.integral_of_le hT] using h

/-- Pointwise duality bound for the genuine pivoted smooth derivative. -/
theorem heatSmoothValue_pivot_duality_bound
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (v dv : SpatialH10 n Ω) :
    |2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) dv)) v| ≤
      2 * ‖spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) dv)‖ * ‖v‖ := by
  let F : SpatialH10 n Ω →L[ℝ] ℝ :=
    spatialGelfandPivotCLMInternal n Ω
      ((spatialH10ValueContinuousInternal n Ω) dv)
  have hF : ‖F v‖ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
  calc
    |2 * F v| = 2 * ‖F v‖ := by rw [← Real.norm_eq_abs, norm_mul]; norm_num
    _ ≤ 2 * (‖F‖ * ‖v‖) := by gcongr
    _ = 2 * ‖F‖ * ‖v‖ := by ring

/-- Young's square bound for the pointwise smooth energy pairing. -/
theorem heatSmoothValue_pivot_duality_bound_sq
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (v dv : SpatialH10 n Ω) :
    |2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) dv)) v| ≤
      ‖spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) dv)‖ ^ 2 + ‖v‖ ^ 2 := by
  have h := heatSmoothValue_pivot_duality_bound n Ω v dv
  have hsq := sq_nonneg
    (‖spatialGelfandPivotCLMInternal n Ω
      ((spatialH10ValueContinuousInternal n Ω) dv)‖ - ‖v‖)
  nlinarith

/-- Uniform smooth-case H-energy estimate on `[0,T]`, in the exact squared
V and V* time-integral quantities. -/
theorem heatSmoothValue_energy_uniform_sq_integrals
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 ≤
      ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 +
        ∫ s in (0 : ℝ)..T,
          (‖spatialGelfandPivotCLMInternal n Ω
            ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ 2 +
            ‖u s‖ ^ 2) := by
  let q : ℝ → ℝ := fun s =>
    ‖spatialGelfandPivotCLMInternal n Ω
      ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ 2 + ‖u s‖ ^ 2
  let a : ℝ → ℝ := fun s =>
    |2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) (u s)|
  have hq : Continuous q := by dsimp [q]; fun_prop (disch := assumption)
  have ha : Continuous a := by dsimp [a]; fun_prop (disch := assumption)
  have hmono : (∫ s in (0 : ℝ)..t, a s) ≤ ∫ s in (0 : ℝ)..t, q s :=
    intervalIntegral.integral_mono ht (ha.intervalIntegrable 0 t)
      (hq.intervalIntegrable 0 t)
      (fun s => heatSmoothValue_pivot_duality_bound_sq n Ω (u s) (deriv u s))
  have hinterval : (∫ s in (0 : ℝ)..t, q s) ≤ ∫ s in (0 : ℝ)..T, q s :=
    intervalIntegral.integral_mono_interval le_rfl ht htT
      (Filter.Eventually.of_forall (fun s => by dsimp [q]; positivity))
      (hq.intervalIntegrable 0 T)
  have henergy := heatSmoothValue_energy_le_integral_abs n Ω u hu t ht
  dsimp [a] at hmono
  dsimp [q] at hinterval
  linarith

/-- Uniform smooth-case H-energy bound by the product of the exact interval
L² norms of the V value and pivoted V* derivative. -/
theorem heatSmoothValue_energy_uniform_L2_product
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2 ≤
      ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 +
        2 * ((∫ s in (0 : ℝ)..T,
          ‖spatialGelfandPivotCLMInternal n Ω
            ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) *
          (∫ s in (0 : ℝ)..T, ‖u s‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
  let f : ℝ → ℝ := fun s =>
    ‖spatialGelfandPivotCLMInternal n Ω
      ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖
  let g : ℝ → ℝ := fun s => ‖u s‖
  let a : ℝ → ℝ := fun s =>
    |2 * (show SpatialH10 n Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) (u s)|
  have hf : Continuous f := by dsimp [f]; fun_prop (disch := assumption)
  have hg : Continuous g := by dsimp [g]; fun_prop (disch := assumption)
  have ha : Continuous a := by dsimp [a]; fun_prop (disch := assumption)
  have hfg : Continuous (fun s => 2 * (f s * g s)) := by fun_prop
  have hmono : (∫ s in (0 : ℝ)..t, a s) ≤
      ∫ s in (0 : ℝ)..t, 2 * (f s * g s) :=
    intervalIntegral.integral_mono ht (ha.intervalIntegrable 0 t)
      (hfg.intervalIntegrable 0 t)
      (fun s => by
        dsimp [a, f, g]
        convert heatSmoothValue_pivot_duality_bound n Ω (u s) (deriv u s) using 1; ring)
  have hinterval : (∫ s in (0 : ℝ)..t, 2 * (f s * g s)) ≤
      ∫ s in (0 : ℝ)..T, 2 * (f s * g s) :=
    intervalIntegral.integral_mono_interval le_rfl ht htT
      (Filter.Eventually.of_forall (fun s => by dsimp [f, g]; positivity))
      (hfg.intervalIntegrable 0 T)
  have hholder := heatContinuous_interval_cauchy_internal f g hf hg T (ht.trans htT)
  have hnormf (s : ℝ) : ‖f s‖ = f s :=
    Real.norm_of_nonneg (by dsimp [f]; positivity)
  have hnormg (s : ℝ) : ‖g s‖ = g s :=
    Real.norm_of_nonneg (by dsimp [g]; positivity)
  have hholder' : (∫ s in (0 : ℝ)..T, f s * g s) ≤
      (∫ s in (0 : ℝ)..T, f s ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ s in (0 : ℝ)..T, g s ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simpa only [hnormf, hnormg] using hholder
  have hscaled : (∫ s in (0 : ℝ)..T, 2 * (f s * g s)) ≤
      2 * ((∫ s in (0 : ℝ)..T, f s ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ s in (0 : ℝ)..T, g s ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hholder' (by norm_num)
  have henergy := heatSmoothValue_energy_le_integral_abs n Ω u hu t ht
  dsimp [a] at hmono
  dsimp [f, g] at hscaled
  linarith

/-- The uniform C¹ estimate expressed as the supremum of H-energy on the
closed source time interval. -/
theorem heatSmoothValue_energy_sSup_L2_product
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T : ℝ) (hT : 0 ≤ T) :
    sSup ((fun t : ℝ => ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ 2) ''
      Set.Icc 0 T) ≤
      ‖(spatialH10ValueContinuousInternal n Ω) (u 0)‖ ^ 2 +
        2 * ((∫ s in (0 : ℝ)..T,
          ‖spatialGelfandPivotCLMInternal n Ω
            ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ (2 : ℝ)) ^
              (1 / (2 : ℝ)) *
          (∫ s in (0 : ℝ)..T, ‖u s‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_rfl, hT⟩, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact heatSmoothValue_energy_uniform_L2_product n Ω u hu T t ht.1 ht.2

end SpaceTimeOptimality.Optimality
