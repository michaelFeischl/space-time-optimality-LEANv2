module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Distinct leaf histories have distinct physical cells meeting in a common face. -/
def IsConforming {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) : Prop :=
  ∀ node ∈ M.leafNodes, ∀ other ∈ M.leafNodes, node ≠ other →
    (a.nodeTriangle node).triangle.closedInterior ≠
        (a.nodeTriangle other).triangle.closedInterior ∧
      (a.nodeTriangle node).triangle.closedInterior ∩
          (a.nodeTriangle other).triangle.closedInterior =
        convexHull ℝ
          (Set.range (a.nodeTriangle node).triangle.points ∩
            Set.range (a.nodeTriangle other).triangle.points)

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
