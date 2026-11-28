module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimNestedMarkedRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedCellDiameterInternal

/-! Quantitative physical descendant geometry of a marked interval prism. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

private theorem interior_of_closed_subset {I J : SpatialInterval} {x : ℝ}
    (h : I.oneDimClosedCell ⊆ J.oneDimClosedCell) (hx : x ∈ Set.Ioo I.left I.right) :
    x ∈ Set.Ioo J.left J.right := by
  have he := (I.oneDimClosedCell_subset_iff_endpoints J).mp h
  exact ⟨lt_of_le_of_lt he.1 hx.1, lt_of_lt_of_le hx.2 he.2⟩

/-- On the region of a marked old fine leaf, the actual fine cell and its
actual outgoing reduced cell lie in midpoint children of their respective
old cells. Both physical lengths decrease at least by a factor of two. -/
theorem markedPrism_child_bounds_internal {P U : OneDimSpaceTimeMesh domain roots tEnd}
    (p : P.PrismTag) (q : U.PrismTag)
    (hregion : (U.cellAtPrismTagInternal q).val.oneDimClosedCell ⊆
      (P.cellAtPrismTagInternal p).val.oneDimClosedCell)
    (hf : ((P.spatial p.1).splitMarkedCellsInternal {(P.cellAtPrismTagInternal p).val}).Refines (U.spatial q.1))
    (hr : ((P.reducedSpatial p.1).splitMarkedCellsInternal
      {(P.reducedCellInternal p.1 (P.cellAtPrismTagInternal p)).val}).Refines (U.reducedSpatial q.1)) :
    let T := (P.cellAtPrismTagInternal p).val
    let C := (P.reducedCellInternal p.1 (P.cellAtPrismTagInternal p)).val
    let J := (U.cellAtPrismTagInternal q).val
    let D := (U.reducedCellInternal q.1 (U.cellAtPrismTagInternal q)).val
    (∃ side, J.oneDimClosedCell ⊆ (T.midpointChild side).oneDimClosedCell) ∧
      (∃ side, D.oneDimClosedCell ⊆ (C.midpointChild side).oneDimClosedCell) ∧
      J.right-J.left ≤ (T.right-T.left)/2 ∧ D.right-D.left ≤ (C.right-C.left)/2 := by
  intro T C J D
  obtain ⟨x,hxl,hxr⟩ := exists_between J.left_lt_right
  have hxJ : x ∈ Set.Ioo J.left J.right := ⟨hxl,hxr⟩
  have hxT := interior_of_closed_subset hregion hxJ
  have hxD := interior_of_closed_subset ((U.reducedCellInternal_iff q.1 (U.cellAtPrismTagInternal q) _).mp rfl) hxJ
  have hxC := interior_of_closed_subset ((P.reducedCellInternal_iff p.1 (P.cellAtPrismTagInternal p) _).mp rfl) hxT
  obtain ⟨b,hb,hl⟩ := OneDimForestMesh.exists_midpointChild_of_refines_marked_internal
    (P.cellAtPrismTagInternal p).property hf (U.cellAtPrismTagInternal q).property hxJ hxT
  obtain ⟨c,hc,hd⟩ := OneDimForestMesh.exists_midpointChild_of_refines_marked_internal
    (P.reducedCellInternal p.1 _).property hr (U.reducedCellInternal q.1 _).property hxD hxC
  exact ⟨⟨b,hb⟩,⟨c,hc⟩,hl,hd⟩

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
