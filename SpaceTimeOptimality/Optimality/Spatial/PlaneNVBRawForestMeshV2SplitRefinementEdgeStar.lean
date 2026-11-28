module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2RefinementEdgeStar
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitSelected

/-! Simultaneous raw split of a corrected V2 physical refinement-edge star. -/

@[expose] public section

open Set
open scoped Classical

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Bisect all current leaves in the marked physical edge star at once.
This is a raw mesh operation; a matched terminal edge star is required for
the later conformity theorem. -/
noncomputable def splitRefinementEdgeStar
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r) :
    PlaneNVBRawForestMeshV2 a :=
  M.splitSelected (M.refinementEdgeStar node)

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
