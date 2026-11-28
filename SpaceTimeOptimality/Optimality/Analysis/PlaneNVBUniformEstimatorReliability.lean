module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedNodalReliability
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialProof
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBEstimatorReliability
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal

/-! Reliability on the fixed planar refinement family, the Radau companion paper, Theorem 4.2. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- Reliability on every space-time mesh. The datum can have one weak
derivative on each slab of the current or an initial partition. -/
theorem planeNVB_estimator_reliability
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) (j : ℕ)
    (spatial : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ C : ℝ,0<C ∧ ∀ {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (I₀ : TimePartition T) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ ≤ C*
        (Real.sqrt (∑ i : Fin Q.time.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val) +
         Real.sqrt (∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val)) := by
  obtain ⟨K,hK,nodal⟩ := planeNVB_selected_nodal_spatial_reliability a p spatial
  refine ⟨Real.sqrt 75+Real.sqrt (3*K)*((j:ℝ)+3),by positivity,?_⟩
  intro T Q I₀ hI x hx f hf
  exact Q.estimatorReliability_of_nodal I₀ j hI p x hx f hf K hK.le (nodal Q j x hx f)

/-- Spatial interpolation supplies the nodal residual estimate. Its use in
Theorem 4.2 gives reliability with a constant fixed before the meshes,
time horizon, load, grading, reverse CFL and projector bounds. -/
theorem planeNVB_uniform_estimator_reliability
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) (j : ℕ)
    (spatial : PlaneNVBLocalScottZhangFamilyInternal a p) :
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ := by
  obtain ⟨C,hC,bound⟩ := planeNVB_estimator_reliability a p j spatial
  refine ⟨⟨C,hC⟩,?_⟩
  intro Cs T P Cg Cr Q _ x hx f hf
  let k : {n : ℕ // 2≤n} := ⟨j+2,Nat.le_add_left 2 j⟩
  have hI := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
  exact bound Q.val P.time hI x hx f hf

/-- The reliability constant is uniform across all planar forests with the prescribed shape bound. -/
theorem planeNVB_shape_uniform_estimator_reliability
    (p : {q : ℕ // 1≤q}) (j : ℕ)
    (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (I₀ : TimePartition T) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ ≤ C*
        (Real.sqrt (∑ i : Fin Q.time.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val) +
         Real.sqrt (∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val)) := by
  obtain ⟨G,hG,marked⟩ := exists_planar_marked_spatial_interpolation p σ (zero_lt_one.trans_le hσ)
  obtain ⟨K,hK,nodal⟩ := planeNVB_shape_selected_nodal_reliability σ hσ p G hG
  refine ⟨Real.sqrt 75+Real.sqrt (3*K)*((j:ℝ)+3),by positivity,?_⟩
  intro Ω r a bounded shape T Q I₀ hI x hx f hf
  apply Q.estimatorReliability_of_nodal I₀ j hI p x hx f hf K hK.le
  apply nodal a shape _ Q j x hx f
  intro M
  obtain ⟨J,hJ,_⟩ := marked M (fun i => shape (M.val.leafNodes.get i)) ∅
  exact ⟨J,hJ⟩

end SpaceTimeOptimality.Optimality
