module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalTimeSearchDataInternal
import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatPracticalCatalogNodeUnique
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal

/-! The uniquely determined temporal polynomial coefficients and local price
on an actual node of the finite time forest. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Every actual candidate interval has one projected trial coefficient vector
and one local temporal price, for the same global trial and original load. -/
theorem heatPracticalCatalogNode_existsUnique
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {tEnd : {t : ℝ // 0 < t}} {P F : TimePartition tEnd}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (hload : HeatModelLoadHasInitialH1 n Ω tEnd P f)
    (I : {x : ℝ × ℝ // x ∈ C}) :
    letI : InnerProductSpace ℝ (SpatialH10Dual n Ω) := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let bounds := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
    let hab := bounds.2.1
    let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo bounds.1 bounds.2.2.1)
    let uI := ((Lp.memLp u).mono_measure hμ).toLp u
    let grad := (heatSpatialGradientCLM_internal n Ω).compLp uI
    ∃! r : (Fin (k.val+1) → SpatialH10 n Ω) × NNReal,
      (∀ d, inner ℝ (uI - heatHilbertSlabPolynomialEvalLp_internal k.val I.val.1 I.val.2 r.1)
          (heatHilbertSlabPolynomialEvalLp_internal k.val I.val.1 I.val.2 d) = 0) ∧
      (∀ g, HasSlabLoadDerivativeInternal
          (fun t => spatialGelfandPivotCLMInternal n Ω (f t)) I.val.1 I.val.2 g →
        (r.2 : ℝ) =
          ‖grad - heatHilbertSlabPolynomialProjection_internal (k.val-1) I.val.1 I.val.2 hab grad‖^2 +
          heatSlabDataOscillationInternal (k.val-2) I.val.1 I.val.2 hab g) := 

by exact SpaceTimeOptimality.Optimality.Providers.heatPracticalCatalogNode_existsUnique

end SpaceTimeOptimality.Optimality

