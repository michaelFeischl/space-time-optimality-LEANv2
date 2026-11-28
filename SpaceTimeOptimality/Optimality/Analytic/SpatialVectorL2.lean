module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Square-integrable Euclidean vector fields on the open spatial domain. -/
@[expose] def SpatialVectorL2 (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) : Type :=
  Lp (EuclideanSpace ℝ (Fin n.val)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n.val))))

end SpaceTimeOptimality.Optimality
