module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicator
public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1
import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal

/-! Existence and uniqueness of the squared source temporal indicator on
one physical slab, with the load derivative constructed from weak H¹. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- The actual bounded-degree Radau defect and the given slabwise H¹ load
have one nonnegative squared temporal-indicator value. -/
theorem heatPhysicalSourceTemporalIndicatorSq_existsUnique :
    ∀ (n : {d : ℕ // 0 < d})
      (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
      [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
      {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
      (s : Fin I.slabCount)
      (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0})
      (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (_hf : HeatModelLoadHasInitialH1 n Ω T I f),
      ∃! η : NNReal, IsHeatPhysicalSourceTemporalIndicatorSqInternal n Ω I j s P f η := by
  intro n Ω hΩ T I j s P f hf
  let := spatialH10DualRieszInnerInternal n Ω
  let : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  have hab := I.cut_strictMono s.castSucc_lt_succ
  obtain ⟨g, hg, hu⟩ :=
    hf.existsUnique_derivative_on_subinterval n Ω T I f s le_rfl hab le_rfl
  have hosc : 0 ≤ heatSlabDataOscillationInternal j _ _ hab g :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨⟨‖heatPhysicalSourceGradientDefectInternal n Ω I j s P‖ ^ 2 +
    heatSlabDataOscillationInternal j _ _ hab g,
    add_nonneg (sq_nonneg _) hosc⟩, ⟨g, hg, rfl⟩, ?_⟩
  rintro η ⟨g', hg', he⟩
  obtain rfl : g' = g := hu g' hg'
  exact Subtype.ext he

end SpaceTimeOptimality.Optimality.Provider
