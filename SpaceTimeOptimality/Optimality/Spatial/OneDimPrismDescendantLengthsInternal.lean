module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedPrismGeometryInternal

/-! Physical size control on marked and unmarked interval prisms, including
the reduced mesh at a newly created interior time endpoint. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

private theorem interior_of_containment {J T : SpatialInterval} {x : ℝ}
    (h : J.oneDimClosedCell ⊆ T.oneDimClosedCell) (hx : x ∈ Set.Ioo J.left J.right) :
    x ∈ Set.Ioo T.left T.right := by
  have he := (J.oneDimClosedCell_subset_iff_endpoints T).mp h
  exact ⟨he.1.trans_lt hx.1,hx.2.trans_le he.2⟩

private theorem length_le_of_interior_refinement {P U : OneDimForestMesh domain roots}
    {J T : SpatialInterval} (href : P.Refines U) (hJ : J ∈ U.cells) (hT : T ∈ P.cells)
    {x : ℝ} (hxJ : x ∈ Set.Ioo J.left J.right) (hxT : x ∈ Set.Ioo T.left T.right) :
    J.right-J.left ≤ T.right-T.left := by
  obtain ⟨C,hC,hsub⟩ := href J hJ
  have he : C = T := by
    by_contra hne
    exact P.cells_interior_disjoint C T hC hT hne x (interior_of_containment hsub hxJ) hxT
  subst C
  have ht := (J.oneDimClosedCell_subset_iff_endpoints T).mp hsub
  exact sub_le_sub ht.2 ht.1

/-- For every prism descendant of a reachable mesh the outgoing reduced
size is at most the old reduced size. At a new interior endpoint it is at
most the old fine size, including in unmarked spatial regions. -/
theorem OneDimSpaceTimeMesh.reachable_prism_endpoint_sizes_internal
    {P U : OneDimSpaceTimeMesh domain roots tEnd} (k : {q : ℕ // 2 ≤ q})
    (href : P.Reachable k U) (p : P.PrismTag) (q : U.PrismTag)
    (hI : U.time.slab q.1 ⊆ P.time.slab p.1)
    (hT : (U.cellAtPrismTagInternal q).val.oneDimClosedCell ⊆ (P.cellAtPrismTagInternal p).val.oneDimClosedCell) :
    let T := (P.cellAtPrismTagInternal p).val
    let C := (P.reducedCellInternal p.1 (P.cellAtPrismTagInternal p)).val
    let J := (U.cellAtPrismTagInternal q).val
    let D := (U.reducedCellInternal q.1 (U.cellAtPrismTagInternal q)).val
    J.right-J.left ≤ T.right-T.left ∧ D.right-D.left ≤ C.right-C.left ∧
      (∀ w, U.time.successor q.1 = some w → U.time.slab w ⊆ P.time.slab p.1 →
        D.right-D.left ≤ T.right-T.left) := by
  intro T C J D
  obtain ⟨x,hl,hr⟩ := exists_between J.left_lt_right
  have hxJ : x ∈ Set.Ioo J.left J.right := ⟨hl,hr⟩
  have hxT := interior_of_containment hT hxJ
  have hxD := interior_of_containment ((U.reducedCellInternal_iff q.1 (U.cellAtPrismTagInternal q) _).mp rfl) hxJ
  have hxC := interior_of_containment ((P.reducedCellInternal_iff p.1 (P.cellAtPrismTagInternal p) _).mp rfl) hxT
  obtain ⟨hf,hred⟩ := reachable_refines_spatial_and_reduced_internal k href q.1 p.1 hI
  have hlT := ((U.cellAtPrismTagInternal q).val.oneDimClosedCell_subset_iff_endpoints _).mp hT
  refine ⟨sub_le_sub hlT.2 hlT.1, length_le_of_interior_refinement hred
    (U.reducedCellInternal q.1 _).property (P.reducedCellInternal p.1 _).property hxD hxC,?_⟩
  intro w hs hw
  have hnext := (reachable_refines_spatial_and_reduced_internal k href w p.1 hw).1
  have hmeet : (P.spatial p.1).Refines (U.reducedSpatial q.1) := by
    unfold TimePartition.successor at hs
    split at hs
    next hi =>
      cases hs
      rw [U.reducedSpatial_of_successor q.1 hi]
      exact OneDimForestMesh.refines_treeMeet_greatest hf hnext
    next => contradiction
  exact length_le_of_interior_refinement hmeet (U.reducedCellInternal q.1 _).property
    (P.cellAtPrismTagInternal p).property hxD hxT

/-- At a new time endpoint internal to the old marked prism, inheriting the
bisection of its fine leaf bounds the selected reduced cell by half that
old fine length. -/
theorem OneDimSpaceTimeMesh.markedPrism_interior_endpoint_half_internal
    {P U : OneDimSpaceTimeMesh domain roots tEnd} (p : P.PrismTag) (q : U.PrismTag)
    (hT : (U.cellAtPrismTagInternal q).val.oneDimClosedCell ⊆ (P.cellAtPrismTagInternal p).val.oneDimClosedCell)
    (hbis : ((P.spatial p.1).splitMarkedCellsInternal {(P.cellAtPrismTagInternal p).val}).Refines (U.reducedSpatial q.1)) :
    let T := (P.cellAtPrismTagInternal p).val
    let D := (U.reducedCellInternal q.1 (U.cellAtPrismTagInternal q)).val
    D.right-D.left ≤ (T.right-T.left)/2 := by
  intro T D
  let J := (U.cellAtPrismTagInternal q).val
  obtain ⟨x,hl,hr⟩ := exists_between J.left_lt_right
  have hx : x ∈ Set.Ioo J.left J.right := ⟨hl,hr⟩
  have hxD := interior_of_containment ((U.reducedCellInternal_iff q.1 (U.cellAtPrismTagInternal q) _).mp rfl) hx
  obtain ⟨_,_,hd⟩ := OneDimForestMesh.exists_midpointChild_of_refines_marked_internal
    (P.cellAtPrismTagInternal p).property hbis (U.reducedCellInternal q.1 _).property hxD (interior_of_containment hT hx)
  exact hd

end SpaceTimeOptimality.Optimality
