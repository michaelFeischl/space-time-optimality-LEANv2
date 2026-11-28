module
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10
@[expose] public section
open TopologicalSpace MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The nominal wrapper is equivalent as a bare type to its one
underlying value-domain element. -/
def SpatialH10.valueEquiv
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) :
    SpatialH10 n Ω ≃ SpatialH10ValueDomain n Ω where
  toFun := SpatialH10.value
  invFun := SpatialH10.mk
  left_inv := by intro u; cases u; rfl
  right_inv := by intro u; rfl

end SpaceTimeOptimality.Optimality
