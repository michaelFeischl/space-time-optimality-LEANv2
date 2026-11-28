module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Smooth real functions with compact support in the spatial domain. -/
@[expose] def SpatialTestFunction (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) : Type :=
  TestFunction Ω ℝ ⊤

end SpaceTimeOptimality.Optimality
