module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength

public section

namespace SpaceTimeOptimality.Optimality

/-- The source's temporal grading and reverse-CFL conditions on the reduced
endpoint mesh, with an inequality for every physical reduced cell. -/
@[expose] def OneDimSpaceTimeMesh.IsAdmissible
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c}) : Prop :=
  (∀ (i : Fin Q.time.slabCount) (h : i.val + 1 < Q.time.slabCount),
    Q.time.slabLength ⟨i.val + 1, h⟩ ≤
      Cgrad.val * Q.time.slabLength i) ∧
  (∀ (i : Fin Q.time.slabCount) (cell : SpatialInterval),
    cell ∈ (Q.reducedSpatial i).cells →
      (Metric.diam cell.oneDimClosedCell) ^ 2 ≤
        CrCFL.val * Q.time.slabLength i)

end SpaceTimeOptimality.Optimality
