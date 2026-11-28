module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2NoFinerInternal

/-! The physical unmatched-neighbor descent relation on current corrected V2 leaves. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

def UnmatchedDescent
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a)
    (current next : PlaneNVBNode r) : Prop :=
  current ∈ M.leafNodes ∧ next ∈ M.leafNodes ∧ current ≠ next ∧
    segment ℝ ((a.nodeTriangle current).triangle.points 0)
        ((a.nodeTriangle current).triangle.points 2) ⊆
      (a.nodeTriangle next).triangle.closedInterior ∧
    ({(a.nodeTriangle next).triangle.points 0,
        (a.nodeTriangle next).triangle.points 2} : Set NVBPlane) ≠
      ({(a.nodeTriangle current).triangle.points 0,
        (a.nodeTriangle current).triangle.points 2} : Set NVBPlane)

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
