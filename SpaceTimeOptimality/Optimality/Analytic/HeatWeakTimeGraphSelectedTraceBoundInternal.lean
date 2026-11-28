module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSmoothIntervalEnergyZeroInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphRestrictedApproximationInternal

/-!
# Restricted smooth energy toward the selected weak-time H trace
-/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped Interval ENNReal Topology

namespace SpaceTimeOptimality.Optimality

private theorem restrictLp_toLp_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (hu : MemLp u 2 volume) (s : Set ℝ) :
    (hu.restrict s).toLp u =
      (LpToLpRestrictCLM ℝ E ℝ volume 2 s) (hu.toLp u) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (hu.restrict s),
    LpToLpRestrictCLM_coeFn ℝ s (hu.toLp u),
    ae_restrict_of_ae (MemLp.coeFn_toLp hu)] with t hleft hrestrict hright
  exact hleft.trans (hrestrict.trans hright).symm

/-- The smooth H energy bound uses only the two actual source-interval L² classes
at every closed-interval time. -/
theorem heatSmoothValue_energy_uniform_restrictedL2_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : ℝ → SpatialH10 n Ω) (hu : ContDiff ℝ 1 u)
    (T : ℝ) (hT : 0 < T)
    (hU : MemLp u 2 (volume.restrict (Ioo 0 T)))
    (hD : MemLp (fun s =>
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv u s)))
      2 (volume.restrict (Ioo 0 T)))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(spatialH10ValueContinuousInternal n Ω) (u t)‖ ^ (2 : ℕ) ≤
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
  have hE := heatSmoothValue_energy_uniform_initial_free n Ω u hu T t hT ht
  simp only [intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo] at hE hUeq hDeq
  rw [integral_add hDi hUi] at hE
  rw [← hUeq, ← hDeq] at hE
  simpa only [d] using hE

/-- Uniform H-energy control of a difference of two smooth graph
approximants by their genuine differences in the two whole-line L² classes. -/
theorem heatSmoothGraph_difference_uniform_restrictedL2_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 (volume.restrict (Ioo 0 T)))
    (hW : ∀ m, MemLp (w m) 2 (volume.restrict (Ioo 0 T)))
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
  have hgm : MemLp g 2 (volume.restrict (Ioo 0 T)) := (hU m).sub (hU k)
  have hwm : MemLp (fun s => w m s - w k s) 2
      (volume.restrict (Ioo 0 T)) := (hW m).sub (hW k)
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
  have hgd : MemLp (fun s => P (deriv g s)) 2
      (volume.restrict (Ioo 0 T)) := by
    rw [hgeq]
    exact hwm
  have hE := heatSmoothValue_energy_uniform_restrictedL2_internal
    n Ω g hg T hT hgm hgd t ht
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
theorem heatSmoothGraph_continuousMap_cauchy_restrictedL2_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 (volume.restrict (Ioo 0 T)))
    (hW : ∀ m, MemLp (w m) 2 (volume.restrict (Ioo 0 T)))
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
  let U : ℕ → Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T)) := fun m => (hU m).toLp (u m)
  let W : ℕ → Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T)) := fun m => (hW m).toLp (w m)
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
      have h := heatSmoothGraph_difference_uniform_restrictedL2_internal
        n Ω T hT u w hu hU hW hderiv m k t.val t.property
      change ‖(spatialH10ValueContinuousInternal n Ω) (u m t.val) -
        (spatialH10ValueContinuousInternal n Ω) (u k t.val)‖ ^ (2 : ℕ) ≤ R
      dsimp only [R, A, U, W]
      rw [dist_eq_norm, dist_eq_norm]
      convert h using 1; ring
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
theorem heatSmoothGraph_continuousMap_limit_restrictedL2_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (w : ℕ → ℝ → SpatialH10Dual n Ω)
    (hu : ∀ m, ContDiff ℝ 1 (u m))
    (hU : ∀ m, MemLp (u m) 2 (volume.restrict (Ioo 0 T)))
    (hW : ∀ m, MemLp (w m) 2 (volume.restrict (Ioo 0 T)))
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
    (heatSmoothGraph_continuousMap_cauchy_restrictedL2_internal
      n Ω T hT u w hu hU hW hderiv hUc hWc)

/-- A restricted L² limit identifies the uniform H limit with the same value
class almost everywhere, by an a.e.-convergent subsequence. -/
theorem heatSmoothGraph_continuousMap_ae_identification_of_Lp_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℝ → SpatialH10 n Ω)
    (hU : ∀ m, MemLp (u m) 2 (volume.restrict (Ioo 0 T)))
    (v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T)))
    (G : C(Icc (0 : ℝ) T, SpatialL2 n Ω))
    (hu : ∀ m, Continuous (u m))
    (hG : Tendsto (fun m : ℕ =>
      (⟨fun t : Icc (0 : ℝ) T =>
          (spatialH10ValueContinuousInternal n Ω) (u m t.val),
        ((spatialH10ValueContinuousInternal n Ω).continuous.comp
          (hu m)).comp continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) T, SpatialL2 n Ω))) atTop (𝓝 G))
    (hUlim : Tendsto (fun m => (hU m).toLp (u m)) atTop (𝓝 v)) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ ht : t ∈ Ioo (0 : ℝ) T,
        G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
          (spatialH10ValueContinuousInternal n Ω) (v t) := by
  obtain ⟨ns, hns, hnslim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hUlim).exists_seq_tendsto_ae
  have hrepr : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ m, ((hU m).toLp (u m)) t = u m t := by
    exact ae_all_iff.mpr (fun m => MemLp.coeFn_toLp (hU m))
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Tendsto (fun i => u (ns i) t) atTop (𝓝 (v t)) := by
    filter_upwards [hnslim, hrepr] with t hlim hr
    simpa only [hr] using hlim
  have hGsub : Tendsto (fun i : ℕ =>
      (⟨fun t : Icc (0 : ℝ) T =>
          (spatialH10ValueContinuousInternal n Ω) (u (ns i) t.val),
        ((spatialH10ValueContinuousInternal n Ω).continuous.comp
          (hu (ns i))).comp continuous_subtype_val⟩ :
        C(Icc (0 : ℝ) T, SpatialL2 n Ω))) atTop (𝓝 G) := by
    simpa only [Function.comp_def] using hG.comp hns.tendsto_atTop
  exact heatSmoothGraph_continuousMap_ae_identification_internal
    n Ω T hT (fun i => u (ns i)) v G (fun i => hu (ns i)) hGsub hae

/-- The selected continuous H trace of every actual weak-time graph member
obeys a bound in the two original source-interval L² classes. -/
theorem heatWeakTimeGraph_selectedHTrace_zero_bound_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (g : HeatWeakTimeGraphInternal n Ω tEnd) :
    ‖(Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g))
        ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩‖ ^ (2 : ℕ) ≤
      (‖spatialH10ValueContinuousInternal n Ω‖ ^ (2 : ℕ) *
        ‖(show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from g.val)‖ ^ (2 : ℕ)) /
        tEnd.val +
      (‖(show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from
            heatWeakTimeGraphDerivativeInternal n Ω tEnd g)‖ ^ (2 : ℕ) +
        ‖(show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from g.val)‖ ^ (2 : ℕ)) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let du : HeatTimeL2VDual n Ω tEnd :=
    heatWeakTimeGraphDerivativeInternal n Ω tEnd g
  let p : HeatWeakTimeDerivativePairsInternal n Ω tEnd :=
    ⟨(g.val, du),
      (heatWeakTimeGraphInternal_hasDerivative_iff n Ω tEnd g du).2 rfl⟩
  obtain ⟨u, w, hU, hW, hu, hderiv, hVu, hWw⟩ :=
    heatWeakTimeGraph_restricted_mollifierPair_internal n Ω tEnd p
  let μ : Measure ℝ := volume.restrict (Ioo 0 tEnd.val)
  let hUr : ∀ m, MemLp (u m) 2 μ := fun m => (hU m).restrict _
  let hWr : ∀ m, MemLp (w m) 2 μ := fun m => (hW m).restrict _
  have hReqU (m : ℕ) : (hUr m).toLp (u m) =
      (LpToLpRestrictCLM ℝ (SpatialH10 n Ω) ℝ volume 2
        (Ioo 0 tEnd.val)) ((hU m).toLp (u m)) :=
    restrictLp_toLp_eq (u m) (hU m) _
  have hReqW (m : ℕ) : (hWr m).toLp (w m) =
      (LpToLpRestrictCLM ℝ (SpatialH10Dual n Ω) ℝ volume 2
        (Ioo 0 tEnd.val)) ((hW m).toLp (w m)) :=
    restrictLp_toLp_eq (w m) (hW m) _
  have hUlim : Tendsto (fun m => (hUr m).toLp (u m)) atTop
      (𝓝 (show Lp (SpatialH10 n Ω) 2 μ from g.val)) := by
    simpa only [hReqU] using hVu
  have hWlim : Tendsto (fun m => (hWr m).toLp (w m)) atTop
      (𝓝 (show Lp (SpatialH10Dual n Ω) 2 μ from du)) := by
    simpa only [hReqW] using hWw
  obtain ⟨G, hG⟩ := heatSmoothGraph_continuousMap_limit_restrictedL2_internal
    n Ω tEnd.val tEnd.property u w hu hUr hWr hderiv
      hUlim.cauchySeq hWlim.cauchySeq
  have hGae := heatSmoothGraph_continuousMap_ae_identification_of_Lp_internal
    n Ω tEnd.val tEnd.property u hUr
      (show Lp (SpatialH10 n Ω) 2 μ from g.val) G
      (fun m => (hu m).continuous) hG hUlim
  have hGvalue : ∀ᵐ t ∂μ,
      ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
        G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
          (heatWeakTimeGraphValueHInternal n Ω tEnd g) t := by
    filter_upwards [hGae, heatWeakTimeGraphValueHInternal_ae n Ω tEnd g]
      with t h1 h2 ht
    exact (h1 ht).trans h2.symm
  let GH : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) :=
    Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)
  have hG_eq : G = GH :=
    (Classical.choose_spec
      (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)).2 G hGvalue
  have h0lim : Tendsto
      (fun m => (spatialH10ValueContinuousInternal n Ω) (u m 0))
      atTop (𝓝 (GH ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩)) := by
    have h := (continuous_eval_const
      (⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩ : Icc (0 : ℝ) tEnd.val)).tendsto G
        |>.comp hG
    change Tendsto
      (fun m => (spatialH10ValueContinuousInternal n Ω) (u m 0))
      atTop (𝓝 (G ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩)) at h
    simpa only [hG_eq] using h
  let L := spatialH10ValueContinuousInternal n Ω
  let A : ℝ := ‖L‖ ^ (2 : ℕ)
  have hpoint (m : ℕ) :
      ‖L (u m 0)‖ ^ (2 : ℕ) ≤
        (A * ‖(hUr m).toLp (u m)‖ ^ (2 : ℕ)) / tEnd.val +
          (‖(hWr m).toLp (w m)‖ ^ (2 : ℕ) +
            ‖(hUr m).toLp (u m)‖ ^ (2 : ℕ)) := by
    have hd : MemLp (fun s =>
        spatialGelfandPivotCLMInternal n Ω
          (L (deriv (u m) s))) 2 μ := by
      have heq : (fun s => spatialGelfandPivotCLMInternal n Ω
          (L (deriv (u m) s))) = w m := funext (hderiv m)
      rw [heq]
      exact hWr m
    have hE := heatSmoothValue_energy_zero_restrictedL2_internal
      n Ω (u m) (hu m) tEnd.val tEnd.property (hUr m) hd
    have hDclass : hd.toLp (fun s =>
        spatialGelfandPivotCLMInternal n Ω (L (deriv (u m) s))) =
        (hWr m).toLp (w m) := by
      apply MemLp.toLp_congr
      exact Filter.Eventually.of_forall (hderiv m)
    rw [hDclass] at hE
    simpa only [L, A] using hE
  have hleft : Tendsto (fun m => ‖L (u m 0)‖ ^ (2 : ℕ))
      atTop (𝓝 (‖GH ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩‖ ^ (2 : ℕ))) :=
    (tendsto_norm.comp h0lim).pow 2
  have hUn : Tendsto (fun m => ‖(hUr m).toLp (u m)‖ ^ (2 : ℕ))
      atTop (𝓝 (‖(show Lp (SpatialH10 n Ω) 2 μ from g.val)‖ ^ (2 : ℕ))) :=
    (tendsto_norm.comp hUlim).pow 2
  have hWn : Tendsto (fun m => ‖(hWr m).toLp (w m)‖ ^ (2 : ℕ))
      atTop (𝓝 (‖(show Lp (SpatialH10Dual n Ω) 2 μ from du)‖ ^ (2 : ℕ))) :=
    (tendsto_norm.comp hWlim).pow 2
  have hright : Tendsto
      (fun m => (A * ‖(hUr m).toLp (u m)‖ ^ (2 : ℕ)) / tEnd.val +
        (‖(hWr m).toLp (w m)‖ ^ (2 : ℕ) +
          ‖(hUr m).toLp (u m)‖ ^ (2 : ℕ))) atTop
      (𝓝 ((A * ‖(show Lp (SpatialH10 n Ω) 2 μ from g.val)‖ ^ (2 : ℕ)) /
        tEnd.val +
        (‖(show Lp (SpatialH10Dual n Ω) 2 μ from du)‖ ^ (2 : ℕ) +
          ‖(show Lp (SpatialH10 n Ω) 2 μ from g.val)‖ ^ (2 : ℕ)))) := by
    exact ((tendsto_const_nhds.mul hUn).div_const tEnd.val).add (hWn.add hUn)
  have hbound := le_of_tendsto_of_tendsto' hleft hright hpoint
  simpa only [L, A, GH, du, μ] using hbound

end SpaceTimeOptimality.Optimality
