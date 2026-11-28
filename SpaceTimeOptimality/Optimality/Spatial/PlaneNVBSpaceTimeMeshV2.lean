module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2

public section

namespace SpaceTimeOptimality.Optimality

/-- A planar space-time mesh with one conforming selection from the same
corrected tagged NVB forest on every time slab. -/
structure PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) (r : ℕ)
    (a : PlaneNVBInitialV2 Ω r) (tEnd : {t : ℝ // 0 < t}) where
  time : TimePartition tEnd
  spatial : Fin time.slabCount → PlaneNVBMeshV2 Ω r a

end SpaceTimeOptimality.Optimality
