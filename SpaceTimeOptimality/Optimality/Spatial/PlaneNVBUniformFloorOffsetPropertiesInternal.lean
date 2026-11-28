module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffsetCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorScalingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorBudgetInternal

/-! Consequences of the canonical least-offset characterization and explicit
transport of the earlier uniform-generation estimates. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

variable {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)

/-- The canonical offset meets the full physical diameter condition. -/
theorem uniformFloorOffset_qualifies (gStar : ℕ) (d : {v : ℝ // 0 < v}) :
    a.uniformFloorQualifiesInternal gStar d.val (a.uniformFloorOffset gStar d) :=
  ((a.uniformFloorOffset_eq_iff gStar d _).mp rfl).1

/-- Every strictly smaller offset fails the physical qualification. -/
theorem not_uniformFloorQualifies_of_lt (gStar : ℕ) (d : {v : ℝ // 0 < v})
    {k : ℕ} (smaller : k < a.uniformFloorOffset gStar d) :
    ¬a.uniformFloorQualifiesInternal gStar d.val k :=
  ((a.uniformFloorOffset_eq_iff gStar d _).mp rfl).2 k smaller

/-- Any qualifying candidate bounds the canonical least offset. -/
theorem uniformFloorOffset_le_of_qualifies (gStar : ℕ) (d : {v : ℝ // 0 < v})
    {k : ℕ} (qualifies : a.uniformFloorQualifiesInternal gStar d.val k) :
    a.uniformFloorOffset gStar d ≤ k :=
  le_of_not_gt fun smaller => a.not_uniformFloorQualifies_of_lt gStar d smaller qualifies

/-- Relaxing the positive diameter threshold cannot increase the least offset. -/
theorem uniformFloorOffset_antitone (gStar : ℕ) {d e : {v : ℝ // 0 < v}}
    (threshold : d.val ≤ e.val) :
    a.uniformFloorOffset gStar e ≤ a.uniformFloorOffset gStar d :=
  a.uniformFloorOffset_le_of_qualifies gStar e fun c hc =>
    (a.uniformFloorOffset_qualifies gStar d c hc).trans threshold

/-- The earlier implementation satisfies the same complete least property.
This migration equality does not change the canonical definition's dependencies. -/
theorem uniformFloorOffset_eq_legacy_internal (gStar : ℕ) (d : {v : ℝ // 0 < v}) :
    a.uniformFloorOffset gStar d = a.uniformFloorOffsetInternal gStar d :=
  (a.uniformFloorOffset_eq_iff gStar d _).mpr (a.uniformFloorOffset_spec_internal gStar d)

/-- The existing five-generation bound applies to the characterized offset. -/
theorem uniformFloorOffset_fourfold (gStar : ℕ) (d e : {v : ℝ // 0 < v})
    (threshold : d.val ≤ 4 * e.val) :
    a.uniformFloorOffset gStar e ≤ a.uniformFloorOffset gStar d + 5 := by
  rw [a.uniformFloorOffset_eq_legacy_internal gStar e,
    a.uniformFloorOffset_eq_legacy_internal gStar d]
  exact a.uniformFloorOffset_fourfold_internal gStar d e threshold

/-- The canonical uniform floor satisfies the existing physical count estimate. -/
theorem uniformFloor_card_le (gStar : ℕ) (d : {v : ℝ // 0 < v}) (L : ℝ)
    (M : PlaneNVBMeshV2 Ω r a)
    (diameters : ∀ c ∈ M.val.cells, diam c ^ 2 ≤ L * d.val) :
    (((PlaneNVBMeshV2.fullGeneration a
      (gStar + a.uniformFloorOffset gStar d)).val.cells.toFinset.card : ℕ) : ℝ) ≤
        max ((r : ℝ) * 2 ^ gStar) (16 * (r : ℝ) * L * M.val.cells.toFinset.card) := by
  rw [a.uniformFloorOffset_eq_legacy_internal gStar d]
  exact a.uniformFloor_card_le_internal gStar d L M diameters

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2
