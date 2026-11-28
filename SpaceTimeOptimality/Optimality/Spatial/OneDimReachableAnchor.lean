module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsOneStepAnchor
public import Mathlib.Logic.Relation

public section

namespace SpaceTimeOptimality.Optimality

/-- Finite reachability from an initial one-dimensional space-time mesh by the
source's spatial bisections and equal temporal subdivisions. The geometric
admissibility conditions are imposed separately on the resulting mesh. -/
@[expose] def OneDimSpaceTimeMesh.Reachable
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (k : {k : ℕ // 2 ≤ k})
    (Q₀ Q : OneDimSpaceTimeMesh domain rootCount tEnd) : Prop :=
  Relation.ReflTransGen (IsOneStep k) Q₀ Q

end SpaceTimeOptimality.Optimality
