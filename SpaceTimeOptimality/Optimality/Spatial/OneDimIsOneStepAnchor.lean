module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsSpatialStepAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsTemporalStepAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- An elementary source subdivision is either one spatial midpoint bisection
or one equal temporal subdivision with inherited child meshes. -/
@[expose] def OneDimSpaceTimeMesh.IsOneStep
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (k : {k : ℕ // 2 ≤ k})
    (P Q : OneDimSpaceTimeMesh domain rootCount tEnd) : Prop :=
  P.IsSpatialStep Q ∨ P.IsTemporalStep Q k

end SpaceTimeOptimality.Optimality
