module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayWellDefinedV2

/-! The least common refinement of two corrected V2 conforming meshes. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The unique conforming mesh whose split history is the union of the two histories. -/
noncomputable def PlaneNVBMeshV2.overlay
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) : PlaneNVBMeshV2 Ω r a :=
  Classical.choose (PlaneNVBMeshV2.overlay_existsUnique M N)

end SpaceTimeOptimality.Optimality
