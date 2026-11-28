module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalMassAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedTemporalAbsenceInternal

/-! The recomputed temporal mass bound charges the exact original marking
set. Extra time subdivisions imposed by grading improve this bound. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

theorem temporal_markedMass_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2, by omega⟩ P.time)
    (reach : Relation.ReflTransGen (RefinementStepInternal ⟨j+2, by omega⟩) P Q)
    (p : {d : ℕ // 1 ≤ d}) (x : SpatialH10 ⟨2, by omega⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by omega⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2, by omega⟩ Ω T I₀ f)
    (Cg : {c : ℝ // 1 ≤ c}) (S : Finset P.BulkTagInternal)
    (children : ∀ i ∈ P.time.closedTimeMarksInternal ⟨j+2, by omega⟩ Cg
        (Finset.univ.filter (fun i => Sum.inl i ∈ S)),
      ∀ b : Fin (temporalSubdivisionCount ⟨j+2, by omega⟩),
        ∃ q, Q.time.slab q = P.time.equalChildSlab i ⟨j+2, by omega⟩ b)
    (δ : ℝ) (hδ : 0 < δ) :
    let hQ := hI.trans (reachable_parent_internal reach).1
    let hxQ := P.first_fe_of_reachable_internal ⟨j+2, by omega⟩ reach p hx
    let u := (planeNVB_projectedTime_existsUnique_internal P.time P.spatial j p x hx f).choose
    let v := (planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hxQ f).choose
    ∃ parent : Fin Q.time.slabCount → Fin P.time.slabCount,
      (∀ q, Q.time.slab q ⊆ P.time.slab (parent q)) ∧
      (∑ q, (Q.measuredLocalSqInternal I₀ j hQ p x hxQ f hf (.inl q)).val) ≤
        (1+δ) * (∑ i, (if Sum.inl i ∈ S then 1/(temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2 else 1) *
          (P.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val) +
        (1+1/δ) * (Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)))^2 *
          ∑ q, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono q.castSucc_lt_succ)
            (PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2, by omega⟩ Ω) (v q-u (parent q)))‖^2 := by
  classical
  intro hQ hxQ u v
  obtain ⟨parent, contained, bound⟩ := P.temporal_massAssembly_internal Q I₀ j hI reach p x hx f hf δ hδ
  refine ⟨parent, contained, bound.trans ?_⟩
  have weights := P.time.temporalMarked_weights_internal Q.time ⟨j+2, by omega⟩
    (Finset.univ.filter (fun i => Sum.inl i ∈ S))
    (fun i hi => P.markedTemporal_absent_internal Q _ Cg S children i (Finset.mem_filter.mp hi).2)
    (fun i => P.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at weights
  exact add_le_add (mul_le_mul_of_nonneg_left weights (by linarith : 0 ≤ 1+δ)) le_rfl

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
