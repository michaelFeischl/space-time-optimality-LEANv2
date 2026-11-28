module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell

public section

namespace SpaceTimeOptimality.Optimality

/-- Containment of physical one-dimensional closed cells is endpoint order. -/
theorem SpatialInterval.oneDimClosedCell_subset_iff_endpoints
    (c d : SpatialInterval) :
    c.oneDimClosedCell ⊆ d.oneDimClosedCell ↔
      d.left ≤ c.left ∧ c.right ≤ d.right := by
  constructor
  · intro h
    have hcLeft :
        (WithLp.toLp 2 (fun _ : Fin 1 => c.left)) ∈ c.oneDimClosedCell := by
      simp [SpatialInterval.oneDimClosedCell, c.left_lt_right.le]
    have hcRight :
        (WithLp.toLp 2 (fun _ : Fin 1 => c.right)) ∈ c.oneDimClosedCell := by
      simp [SpatialInterval.oneDimClosedCell, c.left_lt_right.le]
    have hdLeft := h hcLeft
    have hdRight := h hcRight
    constructor
    · exact (show d.left ≤ c.left ∧ c.left ≤ d.right by
        simpa [SpatialInterval.oneDimClosedCell] using hdLeft).1
    · exact (show d.left ≤ c.right ∧ c.right ≤ d.right by
        simpa [SpatialInterval.oneDimClosedCell] using hdRight).2
  · rintro ⟨hle, hre⟩ x hx
    exact ⟨le_trans hle hx.1, le_trans hx.2 hre⟩

/-- Real interval inclusion and Euclidean physical-cell inclusion agree. -/
theorem SpatialInterval.oneDimClosedCell_subset_iff_Icc_subset
    (c d : SpatialInterval) :
    c.oneDimClosedCell ⊆ d.oneDimClosedCell ↔
      Set.Icc c.left c.right ⊆ Set.Icc d.left d.right := by
  rw [c.oneDimClosedCell_subset_iff_endpoints]
  constructor
  · rintro ⟨hle, hre⟩ x hx
    exact ⟨le_trans hle hx.1, le_trans hx.2 hre⟩
  · intro h
    have hleft := h (show c.left ∈ Set.Icc c.left c.right from
      ⟨le_refl _, c.left_lt_right.le⟩)
    have hright := h (show c.right ∈ Set.Icc c.left c.right from
      ⟨c.left_lt_right.le, le_refl _⟩)
    exact ⟨hleft.1, hright.2⟩

end SpaceTimeOptimality.Optimality
