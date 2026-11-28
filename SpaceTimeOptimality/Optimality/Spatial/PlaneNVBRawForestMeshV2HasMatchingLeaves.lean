module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2

/-!
# Matching labels across full-edge neighbors of a planar V2 raw forest
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Current physical leaves retain matching refinement-edge labels on every
shared full edge. -/
def HasMatchingLeaves {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) : Prop :=
  ∀ node ∈ M.leafNodes, ∀ other ∈ M.leafNodes, node ≠ other →
    (Set.range (a.nodeTriangle node).triangle.points ∩
      Set.range (a.nodeTriangle other).triangle.points).ncard = 2 →
      (({(a.nodeTriangle node).triangle.points 0,
          (a.nodeTriangle node).triangle.points 2} : Set NVBPlane) =
          (Set.range (a.nodeTriangle node).triangle.points ∩
            Set.range (a.nodeTriangle other).triangle.points) ↔
        ({(a.nodeTriangle other).triangle.points 0,
          (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
          (Set.range (a.nodeTriangle node).triangle.points ∩
            Set.range (a.nodeTriangle other).triangle.points))

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
