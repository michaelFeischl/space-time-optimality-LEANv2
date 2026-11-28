module

public import Mathlib.Basic.Real.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- A positive-length spatial interval with ordered endpoints. -/
structure SpatialInterval where
  left : ℝ
  right : ℝ
  left_lt_right : left < right

end SpaceTimeOptimality.Optimality
