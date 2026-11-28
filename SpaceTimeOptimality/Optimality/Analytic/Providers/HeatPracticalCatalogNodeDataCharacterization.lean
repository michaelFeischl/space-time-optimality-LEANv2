module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogNodeData

/-! Full characterization for every candidate coefficient and price pair. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Providers

theorem heatPracticalCatalogNodeData_eq_iff
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {tEnd : {t : ℝ // 0 < t}} {P F : TimePartition tEnd}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C := by assumption)
    {u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))}
    {f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))}
    (hload : HeatModelLoadHasInitialH1 n Ω tEnd P f := by assumption)
    {I : {x : ℝ × ℝ // x ∈ C}}
    {r : (Fin (k.val+1) → SpatialH10 n Ω) × NNReal} :
    r = heatPracticalCatalogNodeDataInternal hC u f hload I ↔
    letI : InnerProductSpace ℝ (SpatialH10Dual n Ω) := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let bounds := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
    let hab := bounds.2.1
    let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo bounds.1 bounds.2.2.1)
    let uI := ((Lp.memLp u).mono_measure hμ).toLp u
    let grad := (heatSpatialGradientCLM_internal n Ω).compLp uI;
      (∀ d, inner ℝ (uI - heatHilbertSlabPolynomialEvalLp_internal k.val I.val.1 I.val.2 r.1)
          (heatHilbertSlabPolynomialEvalLp_internal k.val I.val.1 I.val.2 d) = 0) ∧
      (∀ g, HasSlabLoadDerivativeInternal
          (fun t => spatialGelfandPivotCLMInternal n Ω (f t)) I.val.1 I.val.2 g →
        (r.2 : ℝ) =
          ‖grad - heatHilbertSlabPolynomialProjection_internal (k.val-1) I.val.1 I.val.2 hab grad‖^2 +
          heatSlabDataOscillationInternal (k.val-2) I.val.1 I.val.2 hab g) := by
  constructor
  · rintro rfl
    exact (heatPracticalCatalogNode_existsUnique hC u f hload I).choose_spec.1
  · intro hr
    exact (heatPracticalCatalogNode_existsUnique hC u f hload I).choose_spec.2 r hr

end SpaceTimeOptimality.Optimality.Providers
