module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningWellDefinedV2

/-! The largest common coarsening of two corrected V2 conforming meshes. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The unique conforming mesh whose split history is the intersection of the two histories. -/
noncomputable def PlaneNVBMeshV2.commonCoarsening
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) : PlaneNVBMeshV2 Ω r a :=
  Classical.choose (PlaneNVBMeshV2.commonCoarsening_existsUnique M N)

end SpaceTimeOptimality.Optimality
