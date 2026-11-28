module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorQualifies
public import SpaceTimeOptimality.Optimality.Providers.PlaneNVBUniformFloorOffsetExistsUnique

/-! Existence and uniqueness of the least qualifying uniform spatial offset. -/

public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

/-- A positive diameter threshold determines a unique least qualifying offset. -/
theorem exists_unique_uniformFloorOffset
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (gStar : ℕ) (d : {d : ℝ // 0 < d}) :
    ∃! offset : ℕ,
      a.uniformFloorQualifiesInternal gStar d.val offset ∧
        ∀ k : ℕ, k < offset → ¬a.uniformFloorQualifiesInternal gStar d.val k :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBUniformFloorOffsetExistsUnique

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

