module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2SplitSelected
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-! Selectively bisect leaves across all corrected V2 root trees. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Split a finite selection of current histories simultaneously in all
corrected V2 root trees. Only membership of actual current leaves matters. -/
def splitSelected {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a)
    (P : Finset (PlaneNVBNode r)) : PlaneNVBRawForestMeshV2 a :=
  ⟨fun i => PlaneNVBSelectiveSplitV2.splitSelected P ⟨i, []⟩ (M.refinement i)⟩

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
