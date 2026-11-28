module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullTreeV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2Carrier

/-!
# Raw full uniform planar V2 forest generation
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Split every root of the corrected planar forest exactly `g` times. -/
def fullGeneration {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (g : ℕ) :
    PlaneNVBRawForestMeshV2 a :=
  ⟨fun _ => PlaneNVBUniformTree.fullTree g⟩

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
