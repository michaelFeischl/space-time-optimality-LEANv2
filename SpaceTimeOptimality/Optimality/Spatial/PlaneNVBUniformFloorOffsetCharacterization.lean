module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffset
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBUniformFloorOffsetCharacterization

/-! Complete characterization and uniqueness of the canonical uniform offset. -/

public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

/-- Equality to a candidate is equivalent to qualification and failure at every
smaller offset; this includes the full least property and uniqueness. -/
theorem uniformFloorOffset_eq_iff
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (gStar : ℕ) (d : {d : ℝ // 0 < d}) (offset : ℕ) :
    a.uniformFloorOffset gStar d = offset ↔
      a.uniformFloorQualifiesInternal gStar d.val offset ∧
        ∀ k : ℕ, k < offset → ¬a.uniformFloorQualifiesInternal gStar d.val k :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBUniformFloorOffsetCharacterization

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

