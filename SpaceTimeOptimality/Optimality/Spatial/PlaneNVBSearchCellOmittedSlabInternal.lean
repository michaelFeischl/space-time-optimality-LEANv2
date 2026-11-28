module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellOmittedResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpatialIndicatorInternal

/-! The omitted leaf prices of a whole arbitrary candidate spatial forest
on one fine slab are bounded by the actual fine spatial estimator there. -/

public section

open Set MeasureTheory TopologicalSpace Classical

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)

theorem planeNVBSearchCell_residual_le_indicator_internal (m : Fin (M i).val.leafNodes.length) :
    let n := (M i).val.leafNodes.get m
    volume.real (a.nodeTriangle n).triangle.closedInterior*
      ‖planeNVBPrismVolumeResidualInternal I M j p x hx f i n (List.get_mem _ m)‖^2≤
      (planeNVBSpatialIndicatorSqInternal I M j p x hx f i m : ℝ) := by
  intro n
  let B := a.nodeTriangle n
  let D := a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get (planeNVBReducedCellIndexInternal I M i m))
  let R := planeNVBPrismVolumeResidualInternal I M j p x hx f i n (List.get_mem _ m)
  let E := I.endpointComplementProjection i (j+2) (Lp ℝ 2 (volume.restrict B.triangle.closedInterior))
  let J := planeNVBSelectedFacetEstimatorSqInternal I M j p x hx f i m
  let η : ℝ := (planeNVBSpatialIndicatorSqInternal I M j p x hx f i m).val
  have hid : η=B.estimatorSizeInternal^2*‖R‖^2+
      (D.estimatorSizeInternal^2-B.estimatorSizeInternal^2)*‖E R‖^2+J :=
    planeNVBSpatialIndicatorSq_eq_internal I M j p x hx f i m
  have hs : B.estimatorSizeInternal^2=volume.real B.triangle.closedInterior := Real.sq_sqrt B.area_pos_internal.le
  have hsize := planeNVBReducedCell_size_internal I M i m
  have hd : 0≤D.estimatorSizeInternal^2-B.estimatorSizeInternal^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hsize.1.le hsize.2 2)
  have hj : 0≤J := planeNVBSelectedFacetEstimatorSq_nonneg_internal I M j p x hx f i m
  change volume.real B.triangle.closedInterior*‖R‖^2≤η
  calc
    _ = B.estimatorSizeInternal^2*‖R‖^2 := congrArg (·*‖R‖^2) hs.symm
    _ ≤ B.estimatorSizeInternal^2*‖R‖^2+(D.estimatorSizeInternal^2-B.estimatorSizeInternal^2)*‖E R‖^2+J :=
      (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg ‖E R‖))).trans (le_add_of_nonneg_right hj)
    _ = η := hid.symm

theorem planeNVBSearchCell_omitted_slab_le_indicator_internal :
    let node := fun k => S.val.leafNodes.get k
    let inactive := fun k => ¬ PlaneNVBTree.isInternalAt ((M i).val.refinement (node k).root) (node k).path
    let E := fun k => (planeNVBSearchCellPriceInternal I M j p x hx f I i (node k) : ℝ)
    (∑ k ∈ Finset.univ.filter inactive,E k)≤∑ m,(planeNVBSpatialIndicatorSqInternal I M j p x hx f i m : ℝ) := by
  classical
  intro node inactive E
  let A := Finset.univ.filter inactive
  let fine := fun m => (M i).val.leafNodes.get m
  have anc (k : A) : ∃ m : Fin (M i).val.leafNodes.length,
      (a.nodeTriangle (node k.val)).triangle.closedInterior⊆(a.nodeTriangle (fine m)).triangle.closedInterior := by
    obtain ⟨m,hm,hr,hpre⟩ := PlaneNVBNode.ancestor_leaf_of_not_internalAt ⟨(node k.val).root,[]⟩
      ((M i).val.refinement (node k.val).root) (node k.val).path (Finset.mem_filter.mp k.property).2
    have hleaf : m∈(M i).val.leafNodes := List.mem_flatMap.mpr ⟨(node k.val).root,by simp,hm⟩
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hleaf
    exact ⟨l,a.cell_subset_of_path_prefix _ _ hr (by simpa only [List.nil_append] using hpre)⟩
  let parent := fun k : A => (anc k).choose
  rw [← Finset.sum_coe_sort A E,← Fintype.sum_fiberwise parent (fun k => E k.val)]
  apply Finset.sum_le_sum
  intro m _
  let B := a.nodeTriangle (fine m)
  let emb : {k : A // parent k=m} ↪ Fin S.val.leafNodes.length :=
    ⟨fun k => k.val.val,fun _ _ he => Subtype.ext (Subtype.ext he)⟩
  have hc (k : {k : A // parent k=m}) : (a.nodeTriangle (node (emb k))).triangle.closedInterior⊆B.triangle.closedInterior := by
    have hm := (anc k.val).choose_spec
    change _⊆(a.nodeTriangle (fine (parent k.val))).triangle.closedInterior at hm
    rw [k.property] at hm
    exact hm
  let w := planeNVBPrismVolumeResidualInternal I M j p x hx f i (fine m) (List.get_mem _ m)
  let L := fun k => planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (hc k)) ℝ
  calc
    _ ≤ ∑ k : {k : A // parent k=m},volume.real B.triangle.closedInterior*
        (∫ t, ‖L k (w t)‖^2 ∂volume.restrict (I.slab i)) := by
      apply Finset.sum_le_sum
      intro k _
      exact planeNVBSearchCellPrice_omitted_le_residual_internal I M j p x hx f i
        (node (emb k)) (fine m) (List.get_mem _ m) (hc k) (Finset.mem_filter.mp k.val.property).2
    _ ≤ volume.real B.triangle.closedInterior*‖w‖^2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (S.searchCell_subprism_energy_le_internal emb B hc w) B.area_pos_internal.le
    _ ≤ _ := planeNVBSearchCell_residual_le_indicator_internal I M j p x hx f i m

end SpaceTimeOptimality.Optimality
