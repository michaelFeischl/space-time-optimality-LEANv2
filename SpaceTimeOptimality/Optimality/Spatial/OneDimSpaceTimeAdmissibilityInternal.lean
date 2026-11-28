module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsAdmissibleAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice

public section

namespace SpaceTimeOptimality.Optimality

theorem OneDimSpaceTimeMesh.reducedSpatial_of_successor
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount) (h : i.val + 1 < Q.time.slabCount) :
    Q.reducedSpatial i =
      (Q.spatial i).treeMeet (Q.spatial ⟨i.val + 1, h⟩) := by
  simp [reducedSpatial, h]

theorem OneDimSpaceTimeMesh.reducedSpatial_of_final
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount) (h : ¬ i.val + 1 < Q.time.slabCount) :
    Q.reducedSpatial i = Q.spatial i := by
  simp [reducedSpatial, h]

end SpaceTimeOptimality.Optimality
