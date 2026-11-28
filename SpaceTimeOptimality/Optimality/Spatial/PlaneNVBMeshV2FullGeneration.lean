module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2InvariantInternal

/-!
# Conforming full uniform generations of the corrected planar NVB forest
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBMeshV2

/-- The complete generation `g` of simultaneous NVB bisections of all
corrected V2 roots, as a physically conforming mesh. -/
def fullGeneration {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (g : ℕ) : PlaneNVBMeshV2 Ω r a :=
  ⟨PlaneNVBRawForestMeshV2.fullGeneration a g,
    PlaneNVBRawForestMeshV2.fullGeneration_isConforming a g⟩

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
