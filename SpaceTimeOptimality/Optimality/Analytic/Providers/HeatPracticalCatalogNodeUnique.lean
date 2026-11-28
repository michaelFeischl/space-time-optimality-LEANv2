module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalTimeSearchDataInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionCoefficientsInternal

/-! Unique temporal projection coefficients and the original-load local price
on each actual finite-forest catalog interval. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Providers

/-- Catalog geometry and the original load give a nonvacuous unique pair;
coefficient recovery uses the full Hilbert projection characterization. -/
theorem heatPracticalCatalogNode_existsUnique
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {tEnd : {t : ℝ // 0 < t}} {P F : TimePartition tEnd}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C := by assumption)
    {u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))}
    {f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))}
    (hload : HeatModelLoadHasInitialH1 n Ω tEnd P f := by assumption)
    {I : {x : ℝ × ℝ // x ∈ C}} :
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
          heatSlabDataOscillationInternal (k.val-2) I.val.1 I.val.2 hab g) := by
  letI : InnerProductSpace ℝ (SpatialH10Dual n Ω) := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro bounds hab hμ uI grad
  obtain ⟨i, ha, hb⟩ := bounds.2.2.2
  have coefficients := heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal
    k.val I.val.1 I.val.2 hab uI
  have derivative := HeatModelLoadHasInitialH1.existsUnique_derivative_on_subinterval
    n Ω tEnd P f hload i ha hab hb
  let g := derivative.choose
  let score : NNReal :=
    ⟨‖grad - heatHilbertSlabPolynomialProjection_internal
        (k.val - 1) I.val.1 I.val.2 hab grad‖ ^ 2 +
        heatSlabDataOscillationInternal (k.val - 2) I.val.1 I.val.2 hab g,
      add_nonneg (sq_nonneg _) (heatSlabDataOscillationInternal_nonneg ..)⟩
  refine ⟨(coefficients.choose, score), ⟨coefficients.choose_spec.1, ?_⟩, ?_⟩
  · intro other hother
    have same : other = g := derivative.choose_spec.2 other hother
    exact same.symm ▸ (show (score : ℝ) = _ from rfl)
  · rintro ⟨c, s⟩ ⟨hc, hs⟩
    apply Prod.ext
    · exact coefficients.choose_spec.2 c hc
    · exact Subtype.ext (hs g derivative.choose_spec.1)

end SpaceTimeOptimality.Optimality.Providers
