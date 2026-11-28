module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedGradientDefectSourceIdentityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSlabDataOscillation
public import SpaceTimeOptimality.Optimality.Analytic.HasSlabLoadDerivative
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotCLM
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualRieszInner

/-! The squared temporal indicator on the source degree-bounded trial carrier. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The actual Radau gradient residual plus the oscillation of the given load derivative.
The derivative witness is the physical closed-slab FTC derivative in the exact dual space. -/
def IsHeatPhysicalSourceTemporalIndicatorSqInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)
    (s : Fin I.slabCount)
    (P : {q : PolynomialModule ℝ (SpatialH10 n Ω) // ∀ m, j + 2 < m → q.coeff m = 0})
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (η : NNReal) : Prop :=
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  ∃ g, HasSlabLoadDerivativeInternal
    (fun t => spatialGelfandPivotCLMInternal n Ω (f t))
    (I.cut s.castSucc) (I.cut s.succ) g ∧ η.val =
      ‖heatPhysicalSourceGradientDefectInternal n Ω I j s P‖ ^ 2 +
        heatSlabDataOscillationInternal j _ _ (I.cut_strictMono s.castSucc_lt_succ) g

end SpaceTimeOptimality.Optimality
