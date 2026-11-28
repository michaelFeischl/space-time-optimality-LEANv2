module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetNeighbors

/-! Directed physical interior-facet incidence on a conforming planar NVB mesh. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBMeshV2 Ω r a)

/-- An owner leaf, one of its three facets, and the opposite owner and
its matching facet. Empty neighbor sets contribute no indices. -/
abbrev directedFacetIndexInternal :=
  (n : Fin M.val.leafNodes.length) × (i : Fin 3) × M.facetNeighborsInternal n i

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
