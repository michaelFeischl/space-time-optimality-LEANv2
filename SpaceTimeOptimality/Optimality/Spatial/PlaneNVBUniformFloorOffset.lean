module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffsetExistsUnique

/-! The canonical least qualifying uniform spatial offset. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

/-- The first uniform offset meeting the positive physical diameter threshold. -/
noncomputable def uniformFloorOffset
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (gStar : ℕ) (d : {d : ℝ // 0 < d}) : ℕ :=
  Classical.choose (a.exists_unique_uniformFloorOffset gStar d)

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2
