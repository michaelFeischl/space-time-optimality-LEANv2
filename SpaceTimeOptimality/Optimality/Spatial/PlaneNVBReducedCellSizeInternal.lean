module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEstimatorSize
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellContainersUniqueInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellIndexCharacterization

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal

/-! The unique reduced containing triangle and the two true cell-area length
scales in the planar spatial indicator. -/

@[expose] public section

open Set MeasureTheory Affine TopologicalSpace

namespace SpaceTimeOptimality.Optimality


variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (i : Fin I.slabCount)
    (n : Fin (M i).val.leafNodes.length)

theorem planeNVBReducedCell_existsUnique_internal :
    let B := planeNVBReducedSpatialInternal I M i
    ∃! m : Fin B.val.leafNodes.length, (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior⊆
      (a.nodeTriangle (B.val.leafNodes.get m)).triangle.closedInterior := by
  intro B
  refine ⟨planeNVBReducedCellIndexInternal I M i n,
    (planeNVBReducedCellIndex_characterization I M i n _).mpr rfl, ?_⟩
  intro m hm
  exact (planeNVBReducedCellIndex_characterization I M i n m).mp hm

theorem planeNVBReducedCell_contains_internal :
    (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior⊆
      (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal I M i n))).triangle.closedInterior :=
  (planeNVBReducedCellIndex_characterization I M i n _).mpr rfl

theorem planeNVBReducedCell_size_internal :
    let t := a.nodeTriangle ((M i).val.leafNodes.get n)
    let b := a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))
    0<t.estimatorSizeInternal ∧ t.estimatorSizeInternal≤b.estimatorSizeInternal := by
  intro t b
  exact ⟨Real.sqrt_pos.mpr t.area_pos_internal,Real.sqrt_le_sqrt (measureReal_mono
    (planeNVBReducedCell_contains_internal I M i n) b.triangle.isCompact_closedInterior.measure_ne_top)⟩

end SpaceTimeOptimality.Optimality
