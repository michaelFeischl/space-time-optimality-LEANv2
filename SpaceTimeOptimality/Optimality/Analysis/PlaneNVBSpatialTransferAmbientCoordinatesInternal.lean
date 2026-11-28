module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeAmbientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal

/-! The exact global graph energy of any continuous piecewise time
polynomial with values in the planar physical energy space. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

theorem planeNVBSpatialTransfer_ambientCoordinates_internal (I : TimePartition T)
    (w : C(Icc (0:ℝ) T.val,V₂)) (P : Fin I.slabCount → PolynomialModule ℝ V₂)
    (hw : ∀ i t,t∈Icc (I.cut i.castSucc) (I.cut i.succ) → ∀ ht : t∈Icc 0 T.val,
      w ⟨t,ht⟩=PolynomialModule.eval t (P i)) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      (⇑(show Lp V₂ 2 μT from X.val.1)=ᵐ[μT] fun t => w (projIcc 0 T.val T.property.le t)) ∧
      (∀ i,∀ᵐ t ∂volume.restrict (I.slab i), (show Lp (SpatialH10Dual n₂ Ω) 2 μT from X.val.2.val.2) t=
        J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))) ∧
      heatAmbientXSourceEnergyInternal n₂ Ω T X=(∑ i,oneDimDirichletPolynomialEnergyInternal
        (I.cut i.castSucc) (I.cut i.succ) J (P i))+‖(w ⟨0,le_rfl,T.property.le⟩).value.val‖^2 := by
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  letI : InnerProductSpace ℝ (SpatialH10Dual n₂ Ω) := spatialH10DualRieszInnerInternal _ _
  intro J
  let U (t : ℝ) := w (projIcc 0 T.val T.property.le t)
  have hc : Continuous U := w.continuous.comp continuous_projIcc
  have hmem : MemLp U 2 μT := by
    have hmem₂ := (heatContinuous_memLp_restrict_Ioc_internal U hc T.val).mono_measure
      (Measure.restrict_mono_set volume (show Ioo (0:ℝ) T.val⊆Ioc 0 T.val from fun _ h => ⟨h.1,h.2.le⟩))
    simpa using hmem₂
  let v := hmem.toLp U
  have hv : ⇑v=ᵐ[μT] U := hmem.coeFn_toLp
  have hval (i) (t) (ht : t∈Icc (I.cut i.castSucc) (I.cut i.succ)) : U t=PolynomialModule.eval t (P i) := by
    have hs : t∈Icc 0 T.val := ⟨by rw [← I.cut_zero]; exact (I.cut_strictMono.monotone (Fin.zero_le _)).trans ht.1,
      by rw [← I.cut_last]; exact ht.2.trans (I.cut_strictMono.monotone (Fin.le_last _))⟩
    simpa only [U,projIcc_of_mem _ hs] using hw i t ht hs
  obtain ⟨d,hd,hftc⟩ := I.mapped_piecewisePolynomial_FTC_internal J P U hval
  let pv := heatTimePivotLpInternal n₂ Ω T v
  have hpv : (fun t => J (U t))=ᵐ[μT] (show Lp (SpatialH10Dual n₂ Ω) 2 μT from pv) := by
    filter_upwards [hv,heatTimePivotLpInternal_coeFn_ae_internal n₂ Ω T v] with t h ht
    exact (congrArg J h.symm).trans ht.symm
  let pair : HeatBochnerH1VDualFTCPairs n₂ Ω T :=
    ⟨(pv,d),⟨fun t => J (U t),(J.continuous.comp hc).continuousOn,hpv,hftc⟩⟩
  let X : HeatAmbientXFTCIntersection n₂ Ω T := ⟨(v,pair),rfl⟩
  refine ⟨X,hv,hd,?_⟩
  let z := heatAmbientAsWeakGraphInternal n₂ Ω T X
  let A := spatialH10ValueContinuousInternal n₂ Ω
  let H : C(Icc (0:ℝ) T.val,SpatialL2 n₂ Ω) := ⟨fun t => A (w t),A.continuous.comp w.continuous⟩
  have he : H=(heatWeakTimeGraph_HTrace_existsUnique_internal n₂ Ω T z).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n₂ Ω T z).choose_spec.2
    filter_upwards [hv,heatWeakTimeGraphValueHInternal_ae n₂ Ω T z] with t h hz
    intro ht
    have hT : t∈Icc 0 T.val := ⟨ht.1.le,ht.2.le⟩
    have eqv : v t=w ⟨t,hT⟩ := by simpa only [U,projIcc_of_mem _ hT] using h
    exact (congrArg A eqv.symm).trans hz.symm
  have hl (i) : ⇑v=ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t (P i) := by
    have hm : volume.restrict (I.slab i)≤μT := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    filter_upwards [hv.filter_mono (ae_mono hm),ae_restrict_mem (μ:=volume)
      (measurableSet_Ioc (a:=I.cut i.castSucc) (b:=I.cut i.succ))] with t h ht
    exact h.trans (hval i t ⟨ht.1.le,ht.2⟩)
  rw [heatAmbientXSourceEnergyInternal_eq_gradient_integral,← heatTimeL2V_gradient_norm_sq_integral_internal]
  change ‖d‖^2+‖v‖^2+‖(heatWeakTimeGraph_HTrace_existsUnique_internal n₂ Ω T z).choose _‖^2=_
  rw [← he,add_comm (‖d‖^2),← I.sum_slab_energy_of_ae_internal v _ hl,
    ← I.sum_slab_energy_of_ae_internal d _ hd,← Finset.sum_add_distrib]
  change _+‖A (w _)‖^2=_
  rw [show A (w _)=_ from spatialH10ValueContinuousInternal_apply n₂ Ω (w ⟨0,le_rfl,T.property.le⟩)]
  rfl

end SpaceTimeOptimality.Optimality
