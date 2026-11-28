module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientProjectorCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellValueProjectorCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal

/-! The physical spatial weight on an actual candidate time-forest node. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBCatalogSearchCellPriceInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P F : TimePartition T) (M : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, F.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P F C})
    (I : {q : ℝ × ℝ // q ∈ C.val}) (node : PlaneNVBNode r) : NNReal :=
  let bounds := C.property.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
  let hμ : volume.restrict (Ioo I.val.1 I.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
    Measure.restrict_mono_set volume (Ioo_subset_Ioo bounds.1 bounds.2.2.1)
  let g := planeNVBSearchCellFineGradientInternal F M j p x hx f
  let gI := ((Lp.memLp g).mono_measure hμ).toLp g
  let fI := ((Lp.memLp f).mono_measure hμ).toLp f
  let B := a.nodeTriangle node
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal node) ℝ
  let G := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal node) NVBPlane
  let D := (ContinuousLinearMap.id ℝ _ - B.searchGradientProjectorInternal p.val).comp G
  let V := (ContinuousLinearMap.id ℝ _ - B.searchValueProjectorInternal p.val).comp R
  (⟨‖D.compLp gI‖ ^ 2, sq_nonneg _⟩ : NNReal) +
    (⟨volume.real B.triangle.closedInterior, B.area_pos_internal.le⟩ : NNReal) *
      (⟨‖V.compLp fI‖ ^ 2, sq_nonneg _⟩ : NNReal)

end SpaceTimeOptimality.Optimality
