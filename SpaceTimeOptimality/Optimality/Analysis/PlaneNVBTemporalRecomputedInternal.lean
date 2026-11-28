module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalRecomputedInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal

/-! Recomputed temporal mass on all descendants of a removed planar slab.
Both polynomials are the uniquely selected solves with the same data. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

theorem temporal_recomputedParent_internal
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
    (removed : ∀ q, P.time.slab i ≠ Q.time.slab q) (δ : ℝ) (hδ : 0 < δ) :
    let hQ := hI.trans (reachable_parent_internal reach).1
    let hxQ := P.first_fe_of_reachable_internal ⟨j+2, by omega⟩ reach p hx
    let u := (planeNVB_projectedTime_existsUnique_internal P.time P.spatial j p x hx f).choose
    let v := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hxQ f).choose
    (∑ q : S, (Q.measuredLocalSqInternal I₀ j hQ p x hxQ f hf (.inl q.val)).val) ≤
      (1+δ) * ((P.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val /
        (temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2) +
      (1+1/δ) * (Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)))^2 *
        ∑ q : S, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono q.val.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2, by omega⟩ Ω) (v q.val-u i))‖^2 := by
  intro hQ hxQ u v
  obtain ⟨_, _, coarse⟩ := (planeNVB_projectedTime_existsUnique_internal P.time P.spatial j p x hx f).choose_spec.1
  obtain ⟨_, _, fine⟩ := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hxQ f).choose_spec.1
  exact heatPhysicalTemporal_recomputedParent_internal ⟨2, by omega⟩ Ω P.time Q.time j
    (reachable_parent_internal reach).1 i S contained removed (u i) v (coarse i).1.1 (fun q => (fine q).1.1)
    f _ _ (P.measuredLocalSq_time_internal I₀ j hI p x hx f hf i)
    (Q.measuredLocalSq_time_internal I₀ j hQ p x hxQ f hf) δ hδ

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
