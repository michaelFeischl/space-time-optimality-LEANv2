module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedGroupInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualNormedSpaceInstance
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The real `L²(Ω)` inner-product pivot, as a continuous linear map `H → V*`. -/
noncomputable def spatialGelfandPivotCLMInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    SpatialL2 n Ω →L[ℝ] SpatialH10Dual n Ω :=
  ((ContinuousLinearMap.compL ℝ (SpatialH10 n Ω) (SpatialL2 n Ω) ℝ).flip
    (spatialH10ValueContinuousInternal n Ω)).comp
      (innerSL ℝ (E := SpatialL2 n Ω))

end SpaceTimeOptimality.Optimality
