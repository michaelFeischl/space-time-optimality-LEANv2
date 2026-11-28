module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreResidualTimeRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreResidualVolumeInternal

/-! Finite parent fibers for actual coarse-to-fine cell residual sums. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality


private theorem sum_parent_fibers_internal
    {Fine Coarse : Type*} [Fintype Fine] [Fintype Coarse] [DecidableEq Coarse]
    (parent : Fine → Coarse) (F : Fine → ℝ) :
    (∑ n : Fine, F n) =
      ∑ m : Coarse, ∑ z : {n : Fine // parent n = m}, F z.val := by
  classical
  calc
    (∑ n : Fine, F n) =
        ∑ s : Σ m : Coarse, {n : Fine // parent n = m}, F s.2.val := by
          apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv parent).symm
          intro n
          rfl
    _ = _ := Fintype.sum_sigma _

theorem planeNVBCoreResidual_volumeTime_transfer_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (i : Fin I.slabCount)
    (K : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (K.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt ((M i).val.refinement b.root) b.path)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ)
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p K))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (hcore : ∀ n : Fin (M i).val.leafNodes.length,
      (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal I M i n))).triangle.closedInterior ⊆
      (a.nodeTriangle (K.val.leafNodes.get
        (K.fineCell_coarseParentInternal (M i) history n))).triangle.closedInterior) :
    let BN := PolynomialModule.map ℝ (K.coreFEInclusion_internal (M i) history p) B
    (∑ n : Fin (M i).val.leafNodes.length,
      let C := a.nodeTriangle ((M i).val.leafNodes.get n)
      let D := a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal I M i n))
      let v := planeNVBFECellResidualTimeInternal I (M i) p BN f i n
      C.estimatorSizeInternal ^ 2 * ‖v‖ ^ 2 +
        (D.estimatorSizeInternal ^ 2 - C.estimatorSizeInternal ^ 2) *
          ‖I.endpointComplementProjection i k _ v‖ ^ 2) ≤
    ∑ m : Fin K.val.leafNodes.length,
      let C := a.nodeTriangle (K.val.leafNodes.get m)
      let w := planeNVBFECellResidualTimeInternal I K p B f i m
      C.estimatorSizeInternal ^ 2 * ‖w‖ ^ 2 := by
  intro BN
  let parent := fun n : Fin (M i).val.leafNodes.length =>
    K.fineCell_coarseParentInternal (M i) history n
  let F := fun n : Fin (M i).val.leafNodes.length =>
    let C := a.nodeTriangle ((M i).val.leafNodes.get n)
    let D := a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))
    let v := planeNVBFECellResidualTimeInternal I (M i) p BN f i n
    C.estimatorSizeInternal ^ 2 * ‖v‖ ^ 2 +
      (D.estimatorSizeInternal ^ 2 - C.estimatorSizeInternal ^ 2) *
        ‖I.endpointComplementProjection i k _ v‖ ^ 2
  change (∑ n, F n) ≤ _
  rw [sum_parent_fibers_internal parent F]
  apply Finset.sum_le_sum
  intro m hm
  let C := a.nodeTriangle (K.val.leafNodes.get m)
  let w := planeNVBFECellResidualTimeInternal I K p B f i m
  let ι := {n : Fin (M i).val.leafNodes.length // parent n = m}
  let emb : ι ↪ Fin (M i).val.leafNodes.length :=
    ⟨Subtype.val, Subtype.val_injective⟩
  have hgeom (z : ι) :
      (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal I M i (emb z)))).triangle.closedInterior ⊆
        C.triangle.closedInterior := by
    change (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i z.val))).triangle.closedInterior ⊆
      C.triangle.closedInterior
    simpa only [C, parent, z.property] using hcore z.val
  have hvol := planeNVBCoreResidual_volume_transfer_internal I M i k C emb hgeom w
  have hterms :
      (∑ z : ι, F z.val) =
      (∑ z : ι,
        let l := emb z
        let C' := a.nodeTriangle ((M i).val.leafNodes.get l)
        let D' := a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
          (planeNVBReducedCellIndexInternal I M i l))
        let R := planeNVBSearchCellRestrictLpInternal
          (Measure.restrict_mono_set volume
            ((planeNVBReducedCell_contains_internal I M i l).trans (hgeom z))) ℝ
        let v := R.compLp w
        C'.estimatorSizeInternal ^ 2 * ‖v‖ ^ 2 +
          (D'.estimatorSizeInternal ^ 2 - C'.estimatorSizeInternal ^ 2) *
            ‖I.endpointComplementProjection i k _ v‖ ^ 2) := by
    apply Finset.sum_congr rfl
    intro z hz
    have hv := K.coreCellResidualTime_restrict_internal I i (M i) history p B f z.val
    have hv' : planeNVBFECellResidualTimeInternal I (M i) p BN f i z.val =
        (planeNVBSearchCellRestrictLpInternal
          (Measure.restrict_mono_set volume
            ((planeNVBReducedCell_contains_internal I M i (emb z)).trans (hgeom z))) ℝ).compLp w := by
      rcases z with ⟨n, hn⟩
      change K.fineCell_coarseParentInternal (M i) history n = m at hn
      cases hn
      exact hv
    change F z.val = _
    simp only [F, hv']
    rfl
  rw [hterms]
  exact hvol

end SpaceTimeOptimality.Optimality
