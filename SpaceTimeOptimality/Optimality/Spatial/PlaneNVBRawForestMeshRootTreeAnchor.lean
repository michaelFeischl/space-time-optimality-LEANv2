module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshCarrierAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeCarrierAnchor

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMesh

/-- The selected full-binary tree at one root. -/
def rootTree {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitial Ω r} (M : PlaneNVBRawForestMesh a)
    (i : Fin r) : PlaneNVBRootSplitTree r :=
  ⟨i, M.refinement i⟩

end PlaneNVBRawForestMesh
end SpaceTimeOptimality.Optimality
