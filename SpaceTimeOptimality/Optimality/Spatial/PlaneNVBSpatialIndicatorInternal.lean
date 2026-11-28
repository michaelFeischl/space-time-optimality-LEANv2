module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismVolumeResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectedFacetEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! The physical planar per-prism spatial indicator, with actual triangle
area scales, the selected Radau solution, and all interior facet jumps. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBSpatialIndicatorSqInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length) : NNReal := by
  let node := (M i).val.leafNodes.get n
  let h := (a.nodeTriangle node).estimatorSizeInternal
  let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
    (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
  let R := planeNVBPrismVolumeResidualInternal I M j p x hx f i node
    (List.get_mem (M i).val.leafNodes n)
  let E := I.endpointComplementProjection i (j+2)
    (Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior))
  let J := planeNVBSelectedFacetEstimatorSqInternal I M j p x hx f i n
  have hh : 0 ≤ h := (planeNVBReducedCell_size_internal I M i n).1.le
  have hle : h ≤ H := (planeNVBReducedCell_size_internal I M i n).2
  have hsq : 0 ≤ H^2-h^2 := sub_nonneg.mpr (pow_le_pow_left₀ hh hle 2)
  exact ⟨h^2*‖R‖^2 + (H^2-h^2)*‖E R‖^2 + J,
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hsq (sq_nonneg _)))
      (planeNVBSelectedFacetEstimatorSq_nonneg_internal I M j p x hx f i n)⟩

theorem planeNVBSpatialIndicatorSq_eq_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length) :
    let node := (M i).val.leafNodes.get n
    let h := (a.nodeTriangle node).estimatorSizeInternal
    let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
    let R := planeNVBPrismVolumeResidualInternal I M j p x hx f i node
      (List.get_mem (M i).val.leafNodes n)
    let E := I.endpointComplementProjection i (j+2)
      (Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior))
    (planeNVBSpatialIndicatorSqInternal I M j p x hx f i n).val =
      h^2*‖R‖^2 + (H^2-h^2)*‖E R‖^2 +
        planeNVBSelectedFacetEstimatorSqInternal I M j p x hx f i n := by
  rfl

end SpaceTimeOptimality.Optimality
