module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformOneV2ConformingInternal

/-!
# First conforming uniform planar V2 generation
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The first uniform generation as an actual conforming V2 mesh. -/
def PlaneNVBMeshV2.uniformOne
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    PlaneNVBMeshV2 Ω r a :=
  ⟨PlaneNVBRawForestMeshV2.uniformOne a,
    PlaneNVBRawForestMeshV2.uniformOne_isConforming a⟩

end SpaceTimeOptimality.Optimality
