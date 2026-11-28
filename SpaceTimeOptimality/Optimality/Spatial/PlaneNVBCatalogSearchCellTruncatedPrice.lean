module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogSearchCellPrice
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogInternal

/-! The literal truncated cell weight sums precisely the contained fine time
leaves on which this spatial node was bisected. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBCatalogSearchCellTruncatedPriceInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P F : TimePartition T) (M : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, F.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P F C})
    (I : {q : ℝ × ℝ // q ∈ C.val}) (node : PlaneNVBNode r) : NNReal := by
  classical
  let leaf (i : Fin F.slabCount) : {q : ℝ × ℝ // q ∈ C.val} :=
    ⟨(F.cut i.castSucc, F.cut i.succ), C.property.roots_leaves_subset.2
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
  exact ∑ i : Fin F.slabCount,
    if F.slab i ⊆ Ioc I.val.1 I.val.2 ∧
        PlaneNVBTree.isInternalAt ((M i).val.refinement node.root) node.path then
      planeNVBCatalogSearchCellPriceInternal P F M j p x hx f C (leaf i) node
    else 0

end SpaceTimeOptimality.Optimality
