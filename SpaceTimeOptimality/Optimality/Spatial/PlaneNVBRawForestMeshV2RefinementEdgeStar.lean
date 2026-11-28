module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2Internal

/-! The finite current corrected V2 physical refinement-edge star. -/

@[expose] public section

open Set
open scoped Classical

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Exactly the current leaves whose closed physical cells contain the
whole marked refinement edge. -/
noncomputable def refinementEdgeStar
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r) :
    Finset (PlaneNVBNode r) :=
  (finite_refinementEdge_incidentLeaves M node).toFinset

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
