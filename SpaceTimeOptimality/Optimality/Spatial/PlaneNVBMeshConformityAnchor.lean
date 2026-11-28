module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshLeafNodesAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangle
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMesh

/-- Distinct leaf histories have distinct physical cells meeting in a common face. -/
def IsConforming {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a) : Prop :=
  ∀ node ∈ M.leafNodes, ∀ other ∈ M.leafNodes, node ≠ other →
    (a.nodeTriangle node).triangle.closedInterior ≠
        (a.nodeTriangle other).triangle.closedInterior ∧
      (a.nodeTriangle node).triangle.closedInterior ∩
          (a.nodeTriangle other).triangle.closedInterior =
        convexHull ℝ
          (Set.range (a.nodeTriangle node).triangle.points ∩
            Set.range (a.nodeTriangle other).triangle.points)

end PlaneNVBRawForestMesh
end SpaceTimeOptimality.Optimality
