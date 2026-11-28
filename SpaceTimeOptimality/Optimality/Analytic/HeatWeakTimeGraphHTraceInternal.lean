module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphMollifierStrongPairInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSmoothEnergyOscillationInternal

/-!
# Quantitative passage from smooth graph approximants to the H trace
-/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped Interval ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

/-- A whole-line `L²` class controls the exact source time-interval squared
integral; this will make the smooth energy estimate uniform over `[0,T]`. -/
theorem heatWholeLineL2_controls_interval_sq_internal
    {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (hu : MemLp u 2 volume)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, ‖u t‖ ^ (2 : ℕ)) ≤
      ‖hu.toLp u‖ ^ (2 : ℕ) := by
  have hint : Integrable (fun t : ℝ => ‖u t‖ ^ (2 : ℕ)) volume :=
    hu.integrable_norm_pow (by decide)
  have hnonneg : 0 ≤ᵐ[volume] (fun t : ℝ => ‖u t‖ ^ (2 : ℕ)) :=
    Filter.Eventually.of_forall (fun _ => by positivity)
  have hle : (∫ t in (0 : ℝ)..T, ‖u t‖ ^ (2 : ℕ)) ≤
      ∫ t : ℝ, ‖u t‖ ^ (2 : ℕ) := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_le_integral hint hnonneg
  have hI_nonneg : 0 ≤ ∫ t : ℝ, ‖u t‖ ^ (2 : ℕ) :=
    integral_nonneg (fun _ => by positivity)
  have hnorm : ‖hu.toLp u‖ =
      Real.sqrt (∫ t : ℝ, ‖u t‖ ^ (2 : ℕ)) := by
    rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simpa [Real.sqrt_eq_rpow, ENNReal.toReal_ofReal,
      Real.rpow_natCast, Real.rpow_nonneg hI_nonneg] using
      (rfl : (∫ t : ℝ, ‖u t‖ ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹ =
        (∫ t : ℝ, ‖u t‖ ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹)
  rw [hnorm, Real.sq_sqrt hI_nonneg]
  exact hle

/-- The initial-free smooth energy estimate, bounded entirely by genuine
whole-line `L²(V)` and `L²(V*)` classes. -/
theorem heatSmoothValue_energy_uniform_wholeLineL2_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (hU : MemLp u 2 volume)
    (hD : MemLp (fun s =>
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) 2 volume)
    (T t : ℝ) (hT : 0 < T) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ (2 : ℕ) ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) *
        ‖hU.toLp u‖ ^ (2 : ℕ)) / T +
      (‖hD.toLp (fun s =>
        spatialGelfandPivotCLMInternal n Ω
          ((spatialH10ValueContinuousInternal n Ω) (deriv u s)))‖ ^ (2 : ℕ) +
        ‖hU.toLp u‖ ^ (2 : ℕ)) := by
  have hE := heatSmoothValue_energy_uniform_initial_free n Ω u hu T t hT ht
  have hUle := heatWholeLineL2_controls_interval_sq_internal u hU T hT.le
  have hDle := heatWholeLineL2_controls_interval_sq_internal
    (fun s => spatialGelfandPivotCLMInternal n Ω
      ((spatialH10ValueContinuousInternal n Ω) (deriv u s))) hD T hT.le
  have hUinterval : IntervalIntegrable
      (fun s : ℝ => ‖u s‖ ^ (2 : ℕ)) volume 0 T :=
    (hU.integrable_norm_pow (by decide)).intervalIntegrable
  have hDinterval : IntervalIntegrable
      (fun s : ℝ => ‖spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s))‖ ^ (2 : ℕ))
      volume 0 T :=
    (hD.integrable_norm_pow (by decide)).intervalIntegrable
  rw [intervalIntegral.integral_add hDinterval hUinterval] at hE
  have hfactor :
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) *
          ∫ s in (0 : ℝ)..T, ‖u s‖ ^ (2 : ℕ)) / T ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) *
          ‖hU.toLp u‖ ^ (2 : ℕ)) / T := by
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hUle (by positivity)) hT.le
  linarith

/-- The pivot derivative identity for a smooth mollified value is an exact
pointwise equation for the derivative appearing in the smooth energy bound. -/
theorem heatMollifier_pivot_deriv_eq_internal
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : ℝ → E) (hV : MemLp V 2 volume)
    (W : ℝ → F) (P : E →L[ℝ] F)
    (hgraph : ∀ m : ℕ, ∀ s : ℝ,
      HasDerivAt
        (fun x => P ((((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) x))
        ((((heatTimeUnitMollifierInternal m).normed volume)
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) s) s)
    (m : ℕ) (s : ℝ) :
    P (deriv ((((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V)) s) =
      (((heatTimeUnitMollifierInternal m).normed volume)
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) s := by
  have hsm := heatTimeUnitMollifier_convolution_hasDerivAt_internal V hV m s
  have hp := (P.hasFDerivAt).comp_hasDerivAt s hsm
  have heq := HasDerivAt.unique hp (hgraph m s)
  rw [hsm.deriv]
  simpa only [Function.comp_apply] using heq

/-- Uniform H-energy control of a difference of two smooth graph
approximants by their genuine differences in the two whole-line L² classes. -/
theorem heatSmoothGraph_difference_uniformH_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 volume)
    (hW : ∀ m, MemLp (w m) 2 volume)
    (hderiv : ∀ m s,
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) = w m s)
    (m k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u m t) -
      (spatialH10ValueContinuousInternal n Ω) (u k t)‖ ^ (2 : ℕ) ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) *
        ‖(hU m).toLp (u m) - (hU k).toLp (u k)‖ ^ (2 : ℕ)) / T +
      (‖(hW m).toLp (w m) - (hW k).toLp (w k)‖ ^ (2 : ℕ) +
        ‖(hU m).toLp (u m) - (hU k).toLp (u k)‖ ^ (2 : ℕ)) := by
  let P : SpatialH10 n Ω →L[ℝ] SpatialH10Dual n Ω :=
    (spatialGelfandPivotCLMInternal n Ω).comp
      (spatialH10ValueContinuousInternal n Ω)
  let g : ℝ → SpatialH10 n Ω := fun s => u m s - u k s
  have hg : ContDiff ℝ 1 g := (hu m).sub (hu k)
  have hgm : MemLp g 2 volume := (hU m).sub (hU k)
  have hwm : MemLp (fun s => w m s - w k s) 2 volume := (hW m).sub (hW k)
  have hgeq : (fun s => P (deriv g s)) = fun s => w m s - w k s := by
    funext s
    have hm : DifferentiableAt ℝ (u m) s := ((hu m).differentiable (by norm_num)) s
    have hk : DifferentiableAt ℝ (u k) s := ((hu k).differentiable (by norm_num)) s
    change P (deriv g s) = w m s - w k s
    have hd : deriv g s = deriv (u m) s - deriv (u k) s := by
      have hfun : g = u m - u k := by
        funext x
        simp only [g, Pi.sub_apply]
      rw [hfun]
      exact deriv_sub hm hk
    rw [hd, map_sub]
    simp only [P, ContinuousLinearMap.comp_apply, hderiv m s, hderiv k s]
  have hgd : MemLp (fun s => P (deriv g s)) 2 volume := by
    rw [hgeq]
    exact hwm
  have hE := heatSmoothValue_energy_uniform_wholeLineL2_internal
    n Ω g hg hgm hgd T t hT ht
  have hUclass : hgm.toLp g = (hU m).toLp (u m) - (hU k).toLp (u k) :=
    MemLp.toLp_sub (hU m) (hU k)
  have hDclass : hgd.toLp (fun s => P (deriv g s)) =
      (hW m).toLp (w m) - (hW k).toLp (w k) := by
    calc
      hgd.toLp (fun s => P (deriv g s)) =
          hwm.toLp (fun s => w m s - w k s) :=
        MemLp.toLp_congr hgd hwm (Filter.Eventually.of_forall (fun s => congrFun hgeq s))
      _ = _ := MemLp.toLp_sub (hW m) (hW k)
  rw [← hUclass, ← hDclass]
  simpa only [g, P, ContinuousLinearMap.comp_apply, map_sub] using hE

/-- Strong convergence of the two graph components and the exact smooth
pivot derivative equation make the H-valued restrictions uniformly Cauchy
on the complete closed time interval. -/
theorem heatSmoothGraph_continuousMap_cauchy_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 volume)
    (hW : ∀ m, MemLp (w m) 2 volume)
    (hderiv : ∀ m s,
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) = w m s)
    (hUc : CauchySeq (fun m => (hU m).toLp (u m)))
    (hWc : CauchySeq (fun m => (hW m).toLp (w m))) :
    CauchySeq (fun m : ℕ =>
      (⟨fun t : Icc (0 : ℝ) T =>
          (spatialH10ValueContinuousInternal n Ω) (u m t.val),
        ((spatialH10ValueContinuousInternal n Ω).continuous.comp
          (hu m).continuous).comp continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) T, SpatialL2 n Ω))) := by
  let c : ℕ → C(Icc (0 : ℝ) T, SpatialL2 n Ω) := fun m =>
    ⟨fun t => (spatialH10ValueContinuousInternal n Ω) (u m t.val),
      ((spatialH10ValueContinuousInternal n Ω).continuous.comp
        (hu m).continuous).comp continuous_subtype_val⟩
  let U : ℕ → Lp (SpatialH10 n Ω) 2 volume := fun m => (hU m).toLp (u m)
  let W : ℕ → Lp (SpatialH10Dual n Ω) 2 volume := fun m => (hW m).toLp (w m)
  let A : ℝ := ‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) / T + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hbound (m k : ℕ) :
      dist (c m) (c k) ^ (2 : ℕ) ≤
        A * dist (U m) (U k) ^ (2 : ℕ) +
          dist (W m) (W k) ^ (2 : ℕ) := by
    let R : ℝ := A * dist (U m) (U k) ^ (2 : ℕ) +
      dist (W m) (W k) ^ (2 : ℕ)
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hpoint (t : Icc (0 : ℝ) T) :
        ‖(c m - c k) t‖ ^ (2 : ℕ) ≤ R := by
      have h := heatSmoothGraph_difference_uniformH_internal
        n Ω T hT u w hu hU hW hderiv m k t.val t.property
      change ‖(spatialH10ValueContinuousInternal n Ω) (u m t.val) -
        (spatialH10ValueContinuousInternal n Ω) (u k t.val)‖ ^ (2 : ℕ) ≤ R
      dsimp only [R, A, U, W]
      rw [dist_eq_norm, dist_eq_norm]
      convert h using 1 <;> ring
    have hpoint' (t : Icc (0 : ℝ) T) :
        ‖(c m - c k) t‖ ≤ Real.sqrt R := by
      nlinarith [hpoint t, Real.sq_sqrt hR,
        norm_nonneg ((c m - c k) t), Real.sqrt_nonneg R]
    have hnorm : ‖c m - c k‖ ≤ Real.sqrt R :=
      (ContinuousMap.norm_le (c m - c k) (Real.sqrt_nonneg R)).2 hpoint'
    have hnormsq : ‖c m - c k‖ ^ (2 : ℕ) ≤ R := by
      nlinarith [Real.sq_sqrt hR, norm_nonneg (c m - c k), Real.sqrt_nonneg R]
    simpa only [dist_eq_norm, R] using hnormsq
  have hUdist : Tendsto (fun q : ℕ × ℕ => dist (U q.1) (U q.2))
      atTop (𝓝 (0 : ℝ)) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mp hUc
  have hWdist : Tendsto (fun q : ℕ × ℕ => dist (W q.1) (W q.2))
      atTop (𝓝 (0 : ℝ)) :=
    cauchySeq_iff_tendsto_dist_atTop_0.mp hWc
  have hRlim : Tendsto (fun q : ℕ × ℕ =>
      A * dist (U q.1) (U q.2) ^ (2 : ℕ) +
        dist (W q.1) (W q.2) ^ (2 : ℕ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add] using
      (tendsto_const_nhds.mul (hUdist.pow 2)).add (hWdist.pow 2)
  have hCdist2 : Tendsto (fun q : ℕ × ℕ =>
      dist (c q.1) (c q.2) ^ (2 : ℕ)) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun q => sq_nonneg _)
      (fun q => hbound q.1 q.2) hRlim
  have hCdist : Tendsto (fun q : ℕ × ℕ => dist (c q.1) (c q.2))
      atTop (𝓝 (0 : ℝ)) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hCdist2
    convert hs using 1
    · funext q
      simp only [Function.comp_apply, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (dist_nonneg)]
    · simp
  exact cauchySeq_iff_tendsto_dist_atTop_0.mpr hCdist

/-- Complete H-valued continuous functions provide the uniform limit of
any graph-compatible smooth sequence with Cauchy V/V* L² classes. -/
theorem heatSmoothGraph_continuousMap_limit_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 volume)
    (hW : ∀ m, MemLp (w m) 2 volume)
    (hderiv : ∀ m s,
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) = w m s)
    (hUc : CauchySeq (fun m => (hU m).toLp (u m)))
    (hWc : CauchySeq (fun m => (hW m).toLp (w m))) :
    ∃ G : C(Icc (0 : ℝ) T, SpatialL2 n Ω),
      Tendsto (fun m : ℕ =>
        (⟨fun t : Icc (0 : ℝ) T =>
            (spatialH10ValueContinuousInternal n Ω) (u m t.val),
          ((spatialH10ValueContinuousInternal n Ω).continuous.comp
            (hu m).continuous).comp continuous_subtype_val⟩ :
          C(Icc (0 : ℝ) T, SpatialL2 n Ω))) atTop (𝓝 G) :=
  cauchySeq_tendsto_of_complete
    (heatSmoothGraph_continuousMap_cauchy_internal
      n Ω T hT u w hu hU hW hderiv hUc hWc)

/-- Almost-everywhere pointwise convergence of the V approximants identifies
their uniform H limit with the value-side H class on the actual open interval. -/
theorem heatSmoothGraph_continuousMap_ae_identification_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (v : ℝ → SpatialH10 n Ω)
    (G : C(Icc (0 : ℝ) T, SpatialL2 n Ω))
    (hu : ∀ m, Continuous (u m))
    (hG : Tendsto (fun m : ℕ =>
      (⟨fun t : Icc (0 : ℝ) T =>
          (spatialH10ValueContinuousInternal n Ω) (u m t.val),
        ((spatialH10ValueContinuousInternal n Ω).continuous.comp
          (hu m)).comp continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) T, SpatialL2 n Ω))) atTop (𝓝 G))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Tendsto (fun m => u m t) atTop (𝓝 (v t))) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ ht : t ∈ Ioo (0 : ℝ) T,
        G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
          (spatialH10ValueContinuousInternal n Ω) (v t) := by
  filter_upwards [hae] with t htlim ht
  let x : Icc (0 : ℝ) T := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
  have hlimH : Tendsto
      (fun m => (spatialH10ValueContinuousInternal n Ω) (u m t))
      atTop (𝓝 ((spatialH10ValueContinuousInternal n Ω) (v t))) :=
    (spatialH10ValueContinuousInternal n Ω).continuous.tendsto (v t) |>.comp htlim
  have hlimG : Tendsto
      (fun m => (spatialH10ValueContinuousInternal n Ω) (u m t))
      atTop (𝓝 (G x)) := by
    have heval := (continuous_eval_const x).tendsto G |>.comp hG
    change Tendsto
      (fun m => (spatialH10ValueContinuousInternal n Ω) (u m t))
      atTop (𝓝 (G x)) at heval
    exact heval
  exact tendsto_nhds_unique hlimG hlimH


end SpaceTimeOptimality.Optimality
