module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import Mathlib.Data.Fintype.Prod

/-! Physical opposite owners of a facet in a conforming planar NVB mesh. -/

@[expose] public section

open Set Affine Classical

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

namespace PlaneNVBMeshV2

/-- Finite list of candidate opposite owners of the specified edge.
Membership compares the two genuine endpoint sets of the facets. -/
noncomputable def facetNeighborsInternal (M : PlaneNVBMeshV2 Ω r a) (n : Fin M.val.leafNodes.length) (i : Fin 3) :
    Finset (Fin M.val.leafNodes.length × Fin 3) :=
  Finset.univ.filter fun k => M.val.leafNodes.get n≠M.val.leafNodes.get k.1 ∧
    range (((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).points)=
    range (((a.nodeTriangle (M.val.leafNodes.get k.1)).triangle.faceOpposite k.2).points)

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
