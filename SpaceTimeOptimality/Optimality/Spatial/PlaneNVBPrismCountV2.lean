module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CoverageInternal
public import Mathlib.Data.List.FinRange

public section

namespace SpaceTimeOptimality.Optimality

/-- The sum of physical spatial-cell counts over the planar time slabs. -/
@[expose] noncomputable def PlaneNVBSpaceTimeMeshV2.prismCount
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 Ω r a tEnd) : ℕ :=
  ((List.finRange Q.time.slabCount).map fun i =>
    (Q.spatial i).val.cells.toFinset.card).sum

end SpaceTimeOptimality.Optimality
