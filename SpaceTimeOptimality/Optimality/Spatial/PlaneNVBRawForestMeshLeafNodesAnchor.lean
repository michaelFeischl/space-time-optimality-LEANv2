module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshRootTreeAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeLeafNodesAnchor
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMesh

/-- All leaf histories, retaining their root index and bit path. -/
def leafNodes {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a) :
    List (PlaneNVBNode r) :=
  (List.finRange r).flatMap fun i => (M.rootTree i).leafNodes

end PlaneNVBRawForestMesh
end SpaceTimeOptimality.Optimality
