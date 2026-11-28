module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreResidualRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal

/-! Regroup the outgoing active-cell Laplacians over their actual reduced
containing triangles, using the outgoing condition of Y_I. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBFEEndpointLaplacian_regroup_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i) :
    let N := M i
    let D := planeNVBReducedSpatialInternal I M i
    let parent := planeNVBReducedCellIndexInternal I M i
    let U := PolynomialModule.eval (I.cut i.succ) B.val
    let V : planeNVBConformingFESubmoduleInternal p D := ⟨U.val,B.property.2⟩
    let A (m : Fin D.val.leafNodes.length) := volume.real (a.nodeTriangle (D.val.leafNodes.get m)).triangle.closedInterior
    (∑ n : Fin N.val.leafNodes.length, A (parent n) *
      ‖N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n) U‖^2) ≤
      ∑ m : Fin D.val.leafNodes.length, A m *
        ‖D.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ m) V‖^2 := by
  classical
  intro N D parent U V A
  let LF (n : Fin N.val.leafNodes.length) := N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n) U
  let LD (m : Fin D.val.leafNodes.length) := D.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ m) V
  change (∑ n,A (parent n)*‖LF n‖^2) ≤ ∑ m,A m*‖LD m‖^2
  rw [←Fintype.sum_fiberwise parent (fun n => A (parent n)*‖LF n‖^2)]
  apply Finset.sum_le_sum
  intro m _
  let t := a.nodeTriangle (D.val.leafNodes.get m)
  let emb : {n // parent n=m} ↪ Fin N.val.leafNodes.length := ⟨Subtype.val,Subtype.val_injective⟩
  have hc (n : {n // parent n=m}) :
      (a.nodeTriangle (N.val.leafNodes.get (emb n))).triangle.closedInterior ⊆ t.triangle.closedInterior := by
    have h := planeNVBReducedCell_contains_internal I M i n.val
    change _ ⊆ (a.nodeTriangle (D.val.leafNodes.get (parent n.val))).triangle.closedInterior at h
    rw [n.property] at h
    exact h
  let restriction (n : {n // parent n=m}) := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (hc n)) ℝ
  have eq (n : {n // parent n=m}) : LF n.val = restriction n (LD m) :=
    N.coreCellLaplacian_restrict_internal D p (emb n) m (hc n) U V rfl
  calc
    _ = ∑ n : {n // parent n=m}, A m * ‖restriction n (LD m)‖^2 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [n.property,eq n]
    _ = A m*∑ n : {n // parent n=m}, ‖restriction n (LD m)‖^2 := (Finset.mul_sum ..).symm
    _ ≤ A m*‖LD m‖^2 :=
      mul_le_mul_of_nonneg_left (N.searchCell_subregion_energy_le_internal emb t hc (LD m)) t.area_pos_internal.le

end SpaceTimeOptimality.Optimality
