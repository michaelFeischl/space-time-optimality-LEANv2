module

public import SpaceTimeOptimality.Optimality.Spatial.SpatialInterval
public import Mathlib.Tactic.Linarith

public section

namespace SpaceTimeOptimality.Optimality

/-- One of the two positive-length children cut at the midpoint. -/
@[expose] noncomputable def SpatialInterval.midpointChild (I : SpatialInterval)
    (rightChild : Bool) : SpatialInterval :=
  let mid := (I.left + I.right) / 2
  if rightChild then
    ⟨mid, I.right, by dsimp [mid]; linarith [I.left_lt_right]⟩
  else
    ⟨I.left, mid, by dsimp [mid]; linarith [I.left_lt_right]⟩

end SpaceTimeOptimality.Optimality
