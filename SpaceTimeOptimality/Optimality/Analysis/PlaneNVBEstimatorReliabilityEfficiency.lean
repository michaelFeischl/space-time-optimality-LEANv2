module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBUniformEstimatorReliability
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBEstimatorEfficiency

/-! The physical reliability and efficiency inequalities of the Radau companion paper,
Theorem 4.2 on the planar newest-vertex-bisection family. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- The estimator controls the graph error. Conversely it is controlled by
the graph error and both data oscillations. Only the efficiency inequality
involves the outgoing-to-active diameter ratio. -/
theorem planeNVB_reliability_efficiency_of_spatialApproximation
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) (j : ℕ)
    (spatial : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ {T : {t : ℝ // 0<t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T)
      (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
      (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf₀ : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f),
      letI := spatialH10DualRieszInnerInternal n₂ Ω
      letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
      let hf := hf₀.of_refinement_internal hI
      let g i := (hf.existsUnique_derivative_on_subinterval n₂ Ω T Q.time f i le_rfl
        (Q.time.cut_strictMono i.castSucc_lt_succ) le_rfl).choose
      let E := ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖
      let η := Real.sqrt (∑ i : Fin Q.time.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf₀ (.inl i)).val) +
        Real.sqrt (∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val)
      let oscT := Real.sqrt (∑ i,heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i))
      let oscX := Real.sqrt (∑ i,∑ n,Q.spatialPrismDataOscillationSq p j f i n)
      E ≤ R*η ∧ η ≤ C*Q.outgoingDiameterRatio*(E+oscT+oscX) := by
  obtain ⟨R,hR,rel⟩ := planeNVB_estimator_reliability a p j spatial
  obtain ⟨C,hC,eff⟩ := planeNVB_estimator_efficiency a p
  refine ⟨R,C,hR,hC,?_⟩
  intro T Q I₀ hI x hx f hf₀
  exact ⟨rel Q I₀ hI x hx f hf₀,eff Q I₀ j hI x hx f hf₀⟩

end SpaceTimeOptimality.Optimality
