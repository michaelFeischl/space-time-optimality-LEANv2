module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffset
import Mathlib.Basic.ExistsUnique

/-! Full characterization of the canonical least qualifying uniform offset. -/

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- The unique least-property witness characterizes every candidate. -/
theorem planeNVBUniformFloorOffsetCharacterization
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {gStar : ℕ} {d : {d : ℝ // 0 < d}} {offset : ℕ} :
    a.uniformFloorOffset gStar d = offset ↔
      a.uniformFloorQualifiesInternal gStar d.val offset ∧
        ∀ k : ℕ, k < offset → ¬a.uniformFloorQualifiesInternal gStar d.val k := by
  exact (a.exists_unique_uniformFloorOffset gStar d).choose_eq_iff

end SpaceTimeOptimality.Optimality.Provider
