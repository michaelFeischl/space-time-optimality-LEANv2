module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicator

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFESelectedResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpatialIndicatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! The literal spatial indicator evaluated at an arbitrary physical
finite-element temporal polynomial, with the original common load. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Complete literal expansion of the two cell terms and all directed
interior-face terms. Every norm is on the physical slab and cell or face. -/
theorem planeNVBFEPrismSpatialIndicatorSq_eq_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (M i).val.leafNodes.length) :
    let node := (M i).val.leafNodes.get n
    let h := (a.nodeTriangle node).estimatorSizeInternal
    let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
    let R := planeNVBFECellResidualTimeInternal I (M i) p B.val f i n
    (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val =
      h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val _ R‖^2+
      ∑ l : Fin 3, ∑ s : (M i).facetNeighborsInternal n l,
        let Z := planeNVBFEFacetJumpTimeInternal I (M i) p B.val i ⟨n,l,s⟩
        h*‖Z‖^2+(H-h)*‖I.endpointComplementProjection i k.val _ Z‖^2 := by
  rfl

/-- On the actual selected Radau trial, the generic source formula agrees
with the already installed physical per-prism estimator. -/
theorem planeNVBFEPrismSpatialIndicatorSq_selected_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length) :
    planeNVBFEPrismSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i
      ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
        planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩ f n =
      planeNVBSpatialIndicatorSqInternal I M j p x hx f i n := by
  apply Subtype.ext
  rw [planeNVBFEPrismSpatialIndicatorSq_eq_internal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i
    ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
      planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩ f n]
  conv_rhs => rw [planeNVBSpatialIndicatorSq_eq_internal I M j p x hx f i n]
  dsimp only
  simp only [planeNVBFECellResidualTime_selected_internal I M j p x hx f i n]
  rfl

end SpaceTimeOptimality.Optimality
