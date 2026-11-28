module
public import SpaceTimeOptimality.Optimality.Analytic.HeatBochnerH1VDualFTCPairs
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeFTCIffInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphHTraceActualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedPivotAEInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VDualContinuousRepresentativeUniqueInternal
@[expose] public section
open TopologicalSpace MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

theorem heatFTC_pivot_weak_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (p : HeatBochnerH1VDualFTCPairs n Ω tEnd)
    (hvalue : p.val.1 = heatTimePivotLpInternal n Ω tEnd u) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u p.val.2 := by
  apply (heatWeakTimeDerivative_iff_VDualFTC_internal n Ω tEnd u p.val.2).2
  simpa only [hvalue] using p.property

theorem heatFTC_pivot_HTrace_zero_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (p : HeatBochnerH1VDualFTCPairs n Ω tEnd)
    (hvalue : p.val.1 = heatTimePivotLpInternal n Ω tEnd u) :
    let g : HeatWeakTimeGraphInternal n Ω tEnd :=
      ⟨u, ⟨p.val.2, heatFTC_pivot_weak_internal n Ω tEnd u p hvalue⟩⟩
    let GH : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) :=
      Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)
    let GV : ℝ → SpatialH10Dual n Ω := Classical.choose p.property
    GV 0 = spatialGelfandPivotCLMInternal n Ω
      (GH ⟨0, ⟨le_refl 0, tEnd.property.le⟩⟩) := by
  dsimp only
  let g : HeatWeakTimeGraphInternal n Ω tEnd :=
    ⟨u, ⟨p.val.2, heatFTC_pivot_weak_internal n Ω tEnd u p hvalue⟩⟩
  let GH : C(Icc (0 : ℝ) tEnd.val, SpatialL2 n Ω) :=
    Classical.choose (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)
  let GV : ℝ → SpatialH10Dual n Ω := Classical.choose p.property
  let PH : ℝ → SpatialH10Dual n Ω := fun t =>
    if ht : t ∈ Icc (0 : ℝ) tEnd.val then
      spatialGelfandPivotCLMInternal n Ω (GH ⟨t, ht⟩) else 0
  have hGVc : ContinuousOn GV (Icc (0 : ℝ) tEnd.val) :=
    (Classical.choose_spec p.property).1
  have hGVae : GV =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) :=
    (Classical.choose_spec p.property).2.1
  have hGHae := (Classical.choose_spec
    (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω tEnd g)).1
  have hPHc : ContinuousOn PH (Icc (0 : ℝ) tEnd.val) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Icc (0 : ℝ) tEnd.val).domRestrict PH =
        (spatialGelfandPivotCLMInternal n Ω) ∘ GH := by
      funext t
      change PH t.val = (spatialGelfandPivotCLMInternal n Ω) (GH t)
      simp only [PH, dite_eq_left t.property]
    rw [hEq]
    exact (spatialGelfandPivotCLMInternal n Ω).continuous.comp GH.continuous
  have hPHae : PH =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
      (show Lp (SpatialH10Dual n Ω) 2
        (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) := by
    filter_upwards [hGHae, heatWeakTimeGraphValueHInternal_ae n Ω tEnd g,
      heatTimePivotLpInternal_coeFn_ae_internal n Ω tEnd u,
      ae_restrict_mem measurableSet_Ioo] with t htGH htH htP ht
    have hcc : t ∈ Icc (0 : ℝ) tEnd.val := ⟨ht.1.le, ht.2.le⟩
    change PH t = (show Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Ioo 0 tEnd.val)) from p.val.1) t
    rw [hvalue]
    simp only [PH, dite_eq_left hcc]
    rw [htGH ht, htH]
    exact htP.symm
  have hEq := heatTimeL2VDual_continuousRepresentative_unique n Ω tEnd
    p.val.1 GV PH hGVc hPHc hGVae hPHae
  have h0 := hEq (x := 0) ⟨le_refl 0, tEnd.property.le⟩
  have hcc0 : (0 : ℝ) ∈ Icc (0 : ℝ) tEnd.val :=
    ⟨le_refl 0, tEnd.property.le⟩
  simpa only [GV, PH, dite_eq_left hcc0] using h0

end SpaceTimeOptimality.Optimality
