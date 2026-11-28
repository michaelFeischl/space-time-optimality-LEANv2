module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphHTraceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeTraceInternal

/-!
# Identifying the smooth graph limit with the original heat value class
-/

public section

open TopologicalSpace MeasureTheory Filter Set
open scoped Interval ENNReal Topology Convolution

namespace SpaceTimeOptimality.Optimality

/-- The three-branch reflected value equals the original representative
strictly inside the source time interval. -/
theorem heatEndpointReflectedValue_eq_original_internal
    {E : Type*} [AddZeroClass E]
    (T : ℝ) (v : ℝ → E) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
    let f : ℝ → E := (Ioo (0 : ℝ) T).indicator v
    f t + f (-t) + f (2 * T - t) = v t := by
  dsimp
  have hleft : -t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.1, h.1]
  have hright : 2 * T - t ∉ Ioo (0 : ℝ) T := by
    intro h
    linarith [ht.2, h.2]
  simp only [Set.indicator_of_mem ht, Set.indicator_of_notMem hleft,
    Set.indicator_of_notMem hright, add_zero]

/-- Every member of the exact weak-time graph has an H-valued continuous
representative on the closed source interval, agreeing almost everywhere
with the H image of its original V-valued L² class. Both endpoint values
are therefore defined by this same representative. -/
theorem heatWeakTimeGraph_HTrace_exists_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (g : HeatWeakTimeGraphInternal n Ω tEnd) :
    ∃ G : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
        ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
          G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
            (spatialH10ValueContinuousInternal n Ω)
              ((show Lp (SpatialH10 n Ω) 2
                (volume.restrict (Ioo 0 tEnd.val)) from g.val) t) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let p : HeatWeakTimeDerivativePairsInternal n Ω tEnd :=
    ⟨(g.val, heatWeakTimeGraphDerivativeInternal n Ω tEnd g),
      (heatWeakTimeGraphInternal_hasDerivative_iff n Ω tEnd g
        (heatWeakTimeGraphDerivativeInternal n Ω tEnd g)).2 rfl⟩
  let f : ℝ → SpatialH10 n Ω :=
    (Ioo (0 : ℝ) tEnd.val).indicator
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1)
  let F : ℝ → SpatialH10 n Ω :=
    fun t => f t + f (-t) + f (2 * tEnd.val - t)
  let D : ℝ → SpatialH10Dual n Ω :=
    heatTimeSignedReflectedDerivativeInternal tEnd.val
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.2)
  let P : SpatialH10 n Ω →L[ℝ] SpatialH10Dual n Ω :=
    (spatialGelfandPivotCLMInternal n Ω).comp
      (spatialH10ValueContinuousInternal n Ω)
  obtain ⟨χ, H, hF, hW, hFm, hWm, hχone, _hHae, _hweak,
    hpair, hpivot⟩ := heatWeakTimeGraph_mollifierStrongPair_internal n Ω tEnd p
  let V : ℝ → SpatialH10 n Ω := fun s => (χ s) • F s
  let W : ℝ → SpatialH10Dual n Ω :=
    fun s => (χ s) • D s + (deriv χ s) • H s
  let u : ℕ → ℝ → SpatialH10 n Ω := fun m =>
    ((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V
  let w : ℕ → ℝ → SpatialH10Dual n Ω := fun m =>
    ((heatTimeUnitMollifierInternal m).normed volume)
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
  have hu (m : ℕ) : ContDiff ℝ 1 (u m) :=
    (heatTimeUnitMollifier_convolution_contDiff_internal V hF m).of_le (by simp)
  have hU (m : ℕ) : MemLp (u m) 2 volume := hFm m
  have hW' (m : ℕ) : MemLp (w m) 2 volume := hWm m
  have hgraph (m : ℕ) (s : ℝ) :
      HasDerivAt (fun x => P (u m x)) (w m s) s := hpivot m s
  have hderiv (m : ℕ) (s : ℝ) :
      spatialGelfandPivotCLMInternal n Ω
        ((spatialH10ValueContinuousInternal n Ω) (deriv (u m) s)) =
          w m s := by
    exact heatMollifier_pivot_deriv_eq_internal V hF W P hgraph m s
  have hUc : CauchySeq (fun m => (hU m).toLp (u m)) := by
    exact hpair.fst_nhds.cauchySeq
  have hWc : CauchySeq (fun m => (hW' m).toLp (w m)) := by
    exact hpair.snd_nhds.cauchySeq
  obtain ⟨G, hG⟩ := heatSmoothGraph_continuousMap_limit_internal
    n Ω tEnd.val tEnd.property u w hu hU hW' hderiv hUc hWc
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
      Tendsto (fun m => u m t) atTop (𝓝 (V t)) := by
    have h := (heatTimeSameMollifier_ae_convergence_internal
      V (hF.locallyIntegrable (by norm_num))
      W (hW.locallyIntegrable (by norm_num))).1
    exact ae_restrict_of_ae h
  have hident := heatSmoothGraph_continuousMap_ae_identification_internal
    n Ω tEnd.val tEnd.property u V G (fun m => (hu m).continuous) hG hae
  refine ⟨G, ?_⟩
  filter_upwards [hident] with t htG ht
  have hFt : F t =
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) t := by
    simpa only [F, f] using heatEndpointReflectedValue_eq_original_internal
      tEnd.val
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) t ht
  have hχ : χ t = 1 := hχone t ⟨ht.1.le, ht.2.le⟩
  have hVt : V t =
      (show Lp (SpatialH10 n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) t := by
    simp only [V, hχ, one_smul, hFt]
  rw [htG ht, hVt]

/-- The continuous closed-interval representative agrees with the already
defined genuine `L²(0,T;H)` value class, rather than only a chosen V
representative. -/
theorem heatWeakTimeGraph_HTrace_valueClass_exists_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (g : HeatWeakTimeGraphInternal n Ω tEnd) :
    ∃ G : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
        ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
          G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
            (heatWeakTimeGraphValueHInternal n Ω tEnd g) t := by
  obtain ⟨G, hG⟩ := heatWeakTimeGraph_HTrace_exists_internal n Ω tEnd g
  refine ⟨G, ?_⟩
  filter_upwards [hG, heatWeakTimeGraphValueHInternal_ae n Ω tEnd g] with t htG htH ht
  exact (htG ht).trans htH.symm

/-- The actual graph value has one continuous closed-interval H
representative, including both endpoints. -/
theorem heatWeakTimeGraph_HTrace_existsUnique_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (g : HeatWeakTimeGraphInternal n Ω tEnd) :
    ∃! G : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) tEnd.val)),
        ∀ ht : t ∈ Ioo (0 : ℝ) tEnd.val,
          G ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ =
            (heatWeakTimeGraphValueHInternal n Ω tEnd g) t := by
  obtain ⟨G, hG⟩ := heatWeakTimeGraph_HTrace_valueClass_exists_internal n Ω tEnd g
  refine ⟨G, hG, ?_⟩
  intro K hK
  let r : ℝ → SpatialL2 n Ω :=
    fun t => if ht : t ∈ Icc (0 : ℝ) tEnd.val then G ⟨t, ht⟩ else 0
  let s : ℝ → SpatialL2 n Ω :=
    fun t => if ht : t ∈ Icc (0 : ℝ) tEnd.val then K ⟨t, ht⟩ else 0
  have hr : ContinuousOn r (Icc (0 : ℝ) tEnd.val) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) tEnd.val).domRestrict r = G := by
      funext t
      simp only [Set.domRestrict_apply, r, dif_pos t.property]
    rw [heq]
    exact G.continuous
  have hs : ContinuousOn s (Icc (0 : ℝ) tEnd.val) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) tEnd.val).domRestrict s = K := by
      funext t
      simp only [Set.domRestrict_apply, s, dif_pos t.property]
    rw [heq]
    exact K.continuous
  have hrAE : (heatWeakTimeGraphValueHInternal n Ω tEnd g : ℝ → SpatialL2 n Ω)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) tEnd.val)] r := by
    filter_upwards [hG, ae_restrict_mem measurableSet_Ioo] with t htG ht
    have hcc : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
    simpa only [r, dif_pos hcc] using (htG ht).symm
  have hsAE : (heatWeakTimeGraphValueHInternal n Ω tEnd g : ℝ → SpatialL2 n Ω)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) tEnd.val)] s := by
    filter_upwards [hK, ae_restrict_mem measurableSet_Ioo] with t htK ht
    have hcc : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
    simpa only [s, dif_pos hcc] using (htK ht).symm
  have hrs := heatWeakTimeGraphValueHInternal_continuousRepresentative_unique
    n Ω tEnd g r s hr hs hrAE hsAE
  apply ContinuousMap.ext
  intro t
  have h := hrs t.property
  simpa only [r, s, dif_pos t.property] using h.symm

end SpaceTimeOptimality.Optimality
