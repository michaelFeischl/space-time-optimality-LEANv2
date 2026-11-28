module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2RootTree
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeLeafNodesAnchor
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- All leaf histories, retaining their root index and bit path. -/
def leafNodes {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a) :
    List (PlaneNVBNode r) :=
  (List.finRange r).flatMap fun i => (M.rootTree i).leafNodes

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
