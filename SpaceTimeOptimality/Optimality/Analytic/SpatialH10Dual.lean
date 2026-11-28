module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Complete

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The real continuous dual `V* = H⁻¹(Ω)` of the source-gradient-normed
spatial `V = H₀¹(Ω)` on a bounded spatial domain. -/
@[expose] def SpatialH10Dual
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] : Type :=
  StrongDual ℝ (SpatialH10 n Ω)

end SpaceTimeOptimality.Optimality
