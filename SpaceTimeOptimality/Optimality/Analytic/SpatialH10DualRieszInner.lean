module

public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInner
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InnerProductSpaceInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedSpaceInstance

@[expose] public section

open TopologicalSpace Set

namespace SpaceTimeOptimality.Optimality

/-- The norm-compatible inner product on the actual H⁻¹(Ω) alias. -/
noncomputable def spatialH10DualRieszInnerInternal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    InnerProductSpace ℝ (SpatialH10Dual n Ω) :=
  heatDualRieszInnerInternal (SpatialH10 n Ω)

end SpaceTimeOptimality.Optimality
