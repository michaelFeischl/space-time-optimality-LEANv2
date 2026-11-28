module

public import Mathlib.Data.Nat.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- Number of equal children in a temporal subdivision at Radau degree `k`. -/
@[expose] def temporalSubdivisionCount (k : {k : ℕ // 2 ≤ k}) : ℕ :=
  max 2 (6 - k.val)

end SpaceTimeOptimality.Optimality
