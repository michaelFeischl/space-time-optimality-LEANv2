module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2Carrier

/-!
# First uniform V2 raw planar forest mesh
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- One simultaneous split of every corrected initial root. -/
def uniformOne {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) : PlaneNVBRawForestMeshV2 a :=
  ⟨fun _ => .node () .nil .nil⟩

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
