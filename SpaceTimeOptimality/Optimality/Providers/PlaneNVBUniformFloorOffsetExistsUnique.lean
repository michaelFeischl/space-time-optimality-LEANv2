/- Copyright (c) 2026. All rights reserved. -/
module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorQualifies
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorInternal
import Mathlib.Data.Nat.Find

/-! Leastness and uniqueness for the literal physical floor qualification. -/

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- Every positive threshold has a unique least qualifying uniform offset. -/
theorem planeNVBUniformFloorOffsetExistsUnique
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {gStar : ℕ} {d : {d : ℝ // 0 < d}} :
    ∃! offset : ℕ,
      a.uniformFloorQualifiesInternal gStar d.val offset ∧
        ∀ k : ℕ, k < offset → ¬a.uniformFloorQualifiesInternal gStar d.val k := by
  classical
  have existsOffset : ∃ offset : ℕ,
      a.uniformFloorQualifiesInternal gStar d.val offset :=
    a.exists_uniformFloorQualifies_internal gStar d.val d.property
  refine ⟨Nat.find existsOffset,
    ⟨Nat.find_spec existsOffset, fun _ hk => Nat.find_min existsOffset hk⟩, ?_⟩
  intro offset hoffset
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun hlt =>
      hoffset.2 (Nat.find existsOffset) hlt (Nat.find_spec existsOffset)
  · exact Nat.find_min' existsOffset hoffset.1

end SpaceTimeOptimality.Optimality.Provider
