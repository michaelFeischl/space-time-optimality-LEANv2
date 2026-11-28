module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalDeepReductionInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal

/-! Temporal contraction of the selected planar Galerkin field on all
descendants of an old slab that has been removed by nested refinement. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

theorem temporal_removedParent_internal
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2, by omega⟩ P.time)
    (reach : Relation.ReflTransGen (RefinementStepInternal ⟨j+2, by omega⟩) P Q)
    (p : {d : ℕ // 1 ≤ d}) (x : SpatialH10 ⟨2, by omega⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by omega⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2, by omega⟩ Ω T I₀ f)
    (i : Fin P.time.slabCount) (S : Finset (Fin Q.time.slabCount))
    (contained : ∀ q : S, Q.time.slab q.val ⊆ P.time.slab i)
    (removed : ∀ q, P.time.slab i ≠ Q.time.slab q) :
    letI := spatialH10DualRieszInnerInternal ⟨2, by omega⟩ Ω
    letI : CompleteSpace (SpatialH10Dual ⟨2, by omega⟩ Ω) := by unfold SpatialH10Dual; infer_instance
    let u := (planeNVB_projectedTime_existsUnique_internal P.time P.spatial j p x hx f).choose
    ∃ w : (q : S) → Lp (SpatialH10Dual ⟨2, by omega⟩ Ω) 2
        (volume.restrict (Ioo (Q.time.cut q.val.castSucc) (Q.time.cut q.val.succ))),
      (∀ q, HasSlabLoadDerivativeInternal (fun t => spatialGelfandPivotCLMInternal ⟨2, by omega⟩ Ω (f t))
        (Q.time.cut q.val.castSucc) (Q.time.cut q.val.succ) (w q)) ∧
      (∑ q : S, (‖heatPhysicalGradientDefectInternal ⟨2, by omega⟩ Ω Q.time j q.val (u i)‖^2 +
        heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono q.val.castSucc_lt_succ) (w q))) ≤
        (P.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val /
          (temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2 :=
  heatPhysicalTemporal_removedParent_internal ⟨2, by omega⟩ Ω P.time Q.time j
    (reachable_parent_internal reach).1 i S contained removed _ f _
    (P.measuredLocalSq_time_internal I₀ j hI p x hx f hf i)

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
