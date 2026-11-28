module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2Carrier
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRootSplitTreeCarrierAnchor

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- The selected full-binary tree at one root. -/
def rootTree {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a)
    (i : Fin r) : PlaneNVBRootSplitTree r :=
  ⟨i, M.refinement i⟩

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
