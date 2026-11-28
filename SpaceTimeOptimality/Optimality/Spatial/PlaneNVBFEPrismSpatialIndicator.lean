module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellResidualTime
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFacetJumpTime
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrial
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! The literal per-prism spatial estimator on the full physical slab space,
with the original global load and actual area-based cell/facet weights. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The model's full per-prism spatial formula on the exact source slab
space Y_I, retaining its degree and actual reduced outgoing trace. -/
noncomputable def planeNVBFEPrismSpatialIndicatorSqInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (M i).val.leafNodes.length) : NNReal := by
  let node := (M i).val.leafNodes.get n
  let h := (a.nodeTriangle node).estimatorSizeInternal
  let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
    (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
  let R := planeNVBFECellResidualTimeInternal I (M i) p B.val f i n
  let E := I.endpointComplementProjection i k.val
    (Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior))
  let J := ∑ l : Fin 3, ∑ s : (M i).facetNeighborsInternal n l,
    let Z := planeNVBFEFacetJumpTimeInternal I (M i) p B.val i ⟨n,l,s⟩
    h*‖Z‖^2+(H-h)*‖I.endpointComplementProjection i k.val _ Z‖^2
  have hh : 0≤h := (planeNVBReducedCell_size_internal I M i n).1.le
  have hle : h≤H := (planeNVBReducedCell_size_internal I M i n).2
  have hs : 0≤H^2-h^2 := sub_nonneg.mpr (pow_le_pow_left₀ hh hle 2)
  have hJ : 0≤J := Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun s _ =>
    add_nonneg (mul_nonneg hh (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))
  exact ⟨h^2*‖R‖^2+(H^2-h^2)*‖E R‖^2+J,
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hs (sq_nonneg _))) hJ⟩

end SpaceTimeOptimality.Optimality
