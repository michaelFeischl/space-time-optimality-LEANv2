module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Complete physical closed cells of the V2 selected leaf histories. -/
noncomputable def cells {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) :
    List (Set NVBPlane) :=
  M.leafNodes.map fun node => (a.nodeTriangle node).triangle.closedInterior

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
