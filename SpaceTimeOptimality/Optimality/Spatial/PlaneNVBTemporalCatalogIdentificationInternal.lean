module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTemporalPhysicalLiftInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentMapInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Actual finite-FE moment and catalog identification, conditional only on the
canonical representative and full moment identities produced by the physical lift. -/
public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- The canonical-field and moment outputs of the actual physical lift identify
its included polynomial with the actual original-data catalog polynomial.
All field agreement and evaluated derivative commutation are derived here. -/
theorem planeNVB_temporalMoment_catalogIdentification_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (P₀ : TimePartition T) (k : {q : ℕ // 2 ≤ q})
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P₀ F.time C)
    (p : {q : ℕ // 1 ≤ q}) (R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P₀ f) :
    let S := planeNVBConformingFESubmoduleInternal p R
    let j := k.val-2
    let k' : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
    let solve := planeNVB_projectedTime_existsUnique_internal F.time F.spatial j p x hx f
    let P := solve.choose
    let trial : F.trialStageInternal p k' :=
      ⟨P,F.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let w := (F.trialStageAmbientInternal p k' trial).2
    let vF := (heatPhysicalProjectedTime_continuousRepresentative_internal
      ⟨2,Nat.zero_lt_succ 1⟩ Ω F.time j
      (fun q => planeNVBConformingFESubmoduleInternal p (F.spatial q))
      (fun q => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal F.time F.spatial q)) x f P solve.choose_spec.1).choose
    ∀ (v : ℝ → S)
      (hcanonical : ∀ t : Icc (0 : ℝ) T.val, (v t.val).val = vF t)
      (I : TimePartition T)
      (hnode : ∀ i : Fin I.slabCount, (I.cut i.castSucc,I.cut i.succ) ∈ C)
      (u : (i : Fin I.slabCount) → Lp S 2 (volume.restrict (I.slab i)))
      (B : Fin I.slabCount → PolynomialModule ℝ S)
      (hm : ∀ i, ⇑(u i) =ᵐ[volume.restrict (I.slab i)] v ∧
        IsHeatTimeMomentOnInternal (I.cut i.castSucc) (I.cut i.succ)
          (I.cut_strictMono i.castSucc_lt_succ) (j+2) (u i) (B i)),
    let value : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)) := w.val.1
    (⇑value =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => (v t).val) ∧
    ∀ i : Fin I.slabCount,
      let node : {q : ℝ × ℝ // q ∈ C} :=
        ⟨(I.cut i.castSucc,I.cut i.succ),hnode i⟩
      let catalog := heatTemporalPolynomial_ofCoeffs k.val
        (heatPracticalCatalogNodeDataInternal hC value f hf node).1
      PolynomialModule.map ℝ S.subtype (B i) = catalog ∧
      ∀ t : ℝ,
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (B i))).val =
          PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal catalog) := by
  classical
  intro S j k' solve P trial w vF v hcanonical I hnode u B hm value
  letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p R
  let chosen := (F.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  have hchosen := (F.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1
  have ht : chosen = trial := Subtype.ext hchosen.1
  have hw : w = planeNVBSelectedAmbientXInternal F.time F.spatial j p x hx f :=
    (congrArg (fun z => (F.trialStageAmbientInternal p k' z).2) ht).symm.trans hchosen.2
  have hv : ⇑value =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => (v t).val := by
    have he : value = (show Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)) from
        (planeNVBSelectedAmbientXInternal F.time F.spatial j p x hx f).val.1) :=
      congrArg (fun z : HeatAmbientXFTCIntersection ⟨2,Nat.zero_lt_succ 1⟩ Ω T => z.val.1) hw
    rw [he]
    have hsel := (heatPhysicalProjectedTime_ambient_existsUnique_internal
      ⟨2,Nat.zero_lt_succ 1⟩ Ω F.time j
      (fun q => planeNVBConformingFESubmoduleInternal p (F.spatial q))
      (fun q => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal F.time F.spatial q)) x f P solve.choose_spec.1).choose_spec.1.1
    filter_upwards [hsel,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht hmem
    have hcc : t ∈ Icc (0 : ℝ) T.val := ⟨hmem.1.le,hmem.2.le⟩
    change _ = vF (projIcc 0 T.val T.property.le t) at ht
    rw [projIcc_of_mem _ hcc] at ht
    exact ht.trans (hcanonical ⟨t,hcc⟩).symm
  refine ⟨hv,?_⟩
  intro i node catalog
  let hi := hC.node_endpoint_bounds_internal node.val.1 node.val.2 node.property
  let hμ : volume.restrict (Ioc node.val.1 node.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
    restrict_Ioo_eq_restrict_Ioc.symm.le.trans
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1))
  let valueI := ((Lp.memLp value).mono_measure hμ).toLp value
  have he : S.subtypeL.compLp (u i) = valueI := by
    apply Lp.ext
    filter_upwards [S.subtypeL.coeFn_compLp (u i),(hm i).1,
      hv.filter_mono (ae_mono hμ),
      ((Lp.memLp value).mono_measure hμ).coeFn_toLp] with t hc hu hg hr
    exact hc.trans ((congrArg (fun z : S => z.val) hu).trans (hg.symm.trans hr.symm))
  have hmap0 := heatTimeMomentOn_mapCLM_internal (hm i).2 S.subtypeL
  have hmap : IsHeatTimeMomentOnInternal node.val.1 node.val.2 hi.2.1 (j+2)
      valueI (PolynomialModule.map ℝ S.subtype (B i)) :=
    (congrArg (fun z : Lp (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioc node.val.1 node.val.2)) =>
        IsHeatTimeMomentOnInternal node.val.1 node.val.2 hi.2.1 (j+2) z
          (PolynomialModule.map ℝ S.subtype (B i))) he).mp hmap0
  have hk : j+2 = k.val := Nat.sub_add_cancel k.property
  rw [hk] at hmap
  have hcat := heatPracticalCatalogNode_isMomentOn_internal hC value f hf node
  have heq : PolynomialModule.map ℝ S.subtype (B i) = catalog :=
    (heatTimeMomentOn_existsUnique_internal node.val.1 node.val.2 hi.2.1 k.val valueI).unique
      hmap hcat
  refine ⟨heq,?_⟩
  intro t
  have hfun : (fun s : ℝ => PolynomialModule.eval s catalog) =
      (fun s : ℝ => S.subtypeL (PolynomialModule.eval s (B i))) := by
    funext s
    rw [← heq]
    exact PolynomialModule.eval_map ℝ S.subtype (B i) s
  have hc := heatPolynomialModule_hasDerivAt_eval_internal catalog t
  rw [hfun] at hc
  exact (S.subtypeL.hasFDerivAt.comp_hasDerivAt t
    (heatPolynomialModule_hasDerivAt_eval_internal (B i) t)).unique hc

end SpaceTimeOptimality.Optimality
