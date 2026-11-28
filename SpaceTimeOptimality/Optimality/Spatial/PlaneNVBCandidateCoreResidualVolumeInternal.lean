module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreResidualVolumeTimeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayAdmissibleInternal

/-! The outgoing reduced cell of a three-neighbor candidate lies in the
unique physical core parent of its fine active leaf. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBSpaceTimeMeshV2.core_refines_neighborOverlay_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (i : Fin M.time.slabCount) :
    ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt ((M.spatial i).val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt ((M.neighborOverlayInternal.spatial i).val.refinement z.root) z.path := by
  intro z hz
  exact ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl
    (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr hz)))

theorem PlaneNVBSpaceTimeMeshV2.neighborOverlay_reduced_parent_contains_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (i : Fin M.time.slabCount)
    (n : Fin (M.neighborOverlayInternal.spatial i).val.leafNodes.length) :
    let U := M.neighborOverlayInternal
    let history := M.core_refines_neighborOverlay_internal i
    (a.nodeTriangle ((planeNVBReducedSpatialInternal M.time U.spatial i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal M.time U.spatial i n))).triangle.closedInterior ⊆
      (a.nodeTriangle ((M.spatial i).val.leafNodes.get
        ((M.spatial i).fineCell_coarseParentInternal (U.spatial i) history n))).triangle.closedInterior := by
  intro U history
  let c := (a.nodeTriangle ((planeNVBReducedSpatialInternal M.time U.spatial i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal M.time U.spatial i n))).triangle.closedInterior
  have hc : c ∈ (planeNVBReducedSpatialInternal M.time U.spatial i).val.cells := by
    exact List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩
  obtain ⟨b,hb,hcb⟩ := M.neighborOverlay_reduced_core_cover_internal i c hc
  obtain ⟨node,hnode,rfl⟩ := List.mem_map.mp hb
  obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hnode
  let active := (a.nodeTriangle ((U.spatial i).val.leafNodes.get n)).triangle.closedInterior
  have hactive : active ⊆ c := planeNVBReducedCell_contains_internal M.time U.spatial i n
  have hchosen : active ⊆
      (a.nodeTriangle ((M.spatial i).val.leafNodes.get
        ((M.spatial i).fineCell_coarseParentInternal (U.spatial i) history n))).triangle.closedInterior :=
    (M.spatial i).fineCell_coarseParent_contains_internal (U.spatial i) history n
  have halt : active ⊆
      (a.nodeTriangle ((M.spatial i).val.leafNodes.get m)).triangle.closedInterior :=
    hactive.trans hcb
  have hnonempty : (interior active).Nonempty :=
    ((U.spatial i).cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ n)).1
  have hindex : m = (M.spatial i).fineCell_coarseParentInternal (U.spatial i) history n :=
    (M.spatial i).cell_containers_eq_internal active hnonempty m _ halt hchosen
  simpa only [c, hindex] using hcb

theorem PlaneNVBSpaceTimeMeshV2.neighborOverlay_coreResidual_volumeTime_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (i : Fin M.time.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (M.spatial i)))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    let U := M.neighborOverlayInternal
    let history := M.core_refines_neighborOverlay_internal i
    let BN := PolynomialModule.map ℝ
      ((M.spatial i).coreFEInclusion_internal (U.spatial i) history p) B
    (∑ n : Fin (U.spatial i).val.leafNodes.length,
      let C := a.nodeTriangle ((U.spatial i).val.leafNodes.get n)
      let D := a.nodeTriangle ((planeNVBReducedSpatialInternal M.time U.spatial i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal M.time U.spatial i n))
      let v := planeNVBFECellResidualTimeInternal M.time (U.spatial i) p BN f i n
      C.estimatorSizeInternal ^ 2 * ‖v‖ ^ 2 +
        (D.estimatorSizeInternal ^ 2 - C.estimatorSizeInternal ^ 2) *
          ‖M.time.endpointComplementProjection i k _ v‖ ^ 2) ≤
    ∑ m : Fin (M.spatial i).val.leafNodes.length,
      let C := a.nodeTriangle ((M.spatial i).val.leafNodes.get m)
      let w := planeNVBFECellResidualTimeInternal M.time (M.spatial i) p B f i m
      C.estimatorSizeInternal ^ 2 * ‖w‖ ^ 2 := by
  intro U history BN
  exact planeNVBCoreResidual_volumeTime_transfer_internal M.time U.spatial i (M.spatial i)
    history p k B f (M.neighborOverlay_reduced_parent_contains_internal i)

end SpaceTimeOptimality.Optimality
