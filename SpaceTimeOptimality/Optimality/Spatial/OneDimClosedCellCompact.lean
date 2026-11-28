module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume
public import Mathlib.Topology.Homeomorph.Lemmas

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A closed one-dimensional physical cell is compact in Euclidean space. -/
theorem SpatialInterval.oneDimClosedCell_isCompact (I : SpatialInterval) :
    IsCompact I.oneDimClosedCell := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun (_ : Fin 1) => ℝ)
  have hcell : I.oneDimClosedCell = e ⁻¹' Set.Icc I.left I.right := by
    ext x
    simp [SpatialInterval.oneDimClosedCell, e]
  rw [hcell]
  exact e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc

/-- A closed one-dimensional physical cell is topologically closed. -/
theorem SpatialInterval.oneDimClosedCell_isClosed (I : SpatialInterval) :
    IsClosed I.oneDimClosedCell :=
  I.oneDimClosedCell_isCompact.isClosed

/-- A closed one-dimensional physical cell is Lebesgue measurable. -/
theorem SpatialInterval.oneDimClosedCell_measurableSet (I : SpatialInterval) :
    MeasurableSet I.oneDimClosedCell :=
  I.oneDimClosedCell_isClosed.measurableSet

/-- A positive interval gives a nonempty physical cell. -/
theorem SpatialInterval.oneDimClosedCell_nonempty (I : SpatialInterval) :
    I.oneDimClosedCell.Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin 1 => I.left), ?_⟩
  simp [SpatialInterval.oneDimClosedCell, I.left_lt_right.le]

/-- A positive interval gives a physical cell of positive Euclidean volume. -/
theorem SpatialInterval.oneDimClosedCell_volume_pos (I : SpatialInterval) :
    0 < volume I.oneDimClosedCell := by
  rw [I.oneDimClosedCell_volume]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr I.left_lt_right)

end SpaceTimeOptimality.Optimality
