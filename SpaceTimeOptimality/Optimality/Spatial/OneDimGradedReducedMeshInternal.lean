module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceTreeMeetInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedSplitInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayCountInternal

/-! Physical two-to-one grading at outgoing endpoints and on search overlays. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

private theorem oneDim_coarse_neighbor_length_of_surviving_leaf
    (P S : OneDimForestMesh domain roots) (href : P.Refines S) (hg : S.IsTwoToOneGraded)
    {a b : SpatialInterval} (hadj : P.AreAdjacentCells a b) (ha : a ∈ S.cells) :
    a.right-a.left ≤ 2*(b.right-b.left) := by
  classical
  let A : {c // c ∈ S.cells} := ⟨a,ha⟩
  let B : {c // c ∈ P.cells} := ⟨b,hadj.2.1⟩
  have hbounds := P.cell_inside b hadj.2.1
  have habounds := S.cell_inside a ha
  have hlen (c : SpatialInterval) (hc : c ∈ S.cells) (had : S.AreAdjacentCells a c)
      (hsub : c.oneDimClosedCell ⊆ b.oneDimClosedCell) : a.right-a.left ≤ 2*(b.right-b.left) := by
    obtain ⟨hl,hr⟩ := (c.oneDimClosedCell_subset_iff_endpoints b).mp hsub
    linarith only [(hg a c had).1,hl,hr]
  rcases hadj.2.2 with h|h
  · have hlo : domain.left < a.right := habounds.1.trans_lt a.left_lt_right
    have hhi : a.right < domain.right := h ▸ b.left_lt_right.trans_le hbounds.2
    have hy : a.right ∈ S.cellInteriorFaceCoordinates A := by
      change a.right ∈ ({a.left,a.right} : Finset ℝ).filter (fun y => domain.left < y ∧ y < domain.right)
      simp [hlo,hhi]
    have hx := ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots S A _).mp hy).1
    obtain ⟨⟨_,r⟩,⟨_,hr,_,hrx⟩,_⟩ := (oneDimInteriorFace_owner_existsUnique domain roots S _).mp hx
    have hsub := graded_right_leaf_in_parent href ⟨r,hr⟩ B hrx (by exact h.ge) (by exact h.trans_lt b.left_lt_right)
    exact hlen r hr ⟨ha,hr,Or.inl hrx.symm⟩ hsub
  · have hlo : domain.left < a.left := (hbounds.1.trans_lt b.left_lt_right).trans_eq h
    have hhi : a.left < domain.right := a.left_lt_right.trans_le habounds.2
    have hy : a.left ∈ S.cellInteriorFaceCoordinates A := by
      change a.left ∈ ({a.left,a.right} : Finset ℝ).filter (fun y => domain.left < y ∧ y < domain.right)
      simp [hlo,hhi]
    have hx := ((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots S A _).mp hy).1
    obtain ⟨⟨l,_⟩,⟨hl,_,hlx,_⟩,_⟩ := (oneDimInteriorFace_owner_existsUnique domain roots S _).mp hx
    have hsub := graded_left_leaf_in_parent href ⟨l,hl⟩ B hlx (by exact b.left_lt_right.trans_eq h) (by exact h.ge)
    exact hlen l hl ⟨ha,hl,Or.inr hlx⟩ hsub

/-- The largest common coarsening of two graded interval forests is graded,
including adjacencies whose two leaves originate in different forests. -/
theorem OneDimForestMesh.treeMeet_isTwoToOneGraded
    (M N : OneDimForestMesh domain roots) (hM : M.IsTwoToOneGraded) (hN : N.IsTwoToOneGraded) :
    (M.treeMeet N).IsTwoToOneGraded := by
  let P := M.treeMeet N
  have hbound (a b : SpatialInterval) (h : P.AreAdjacentCells a b) : a.right-a.left ≤ 2*(b.right-b.left) := by
    rcases M.treeMeet_cells_mem_left_or_right N a h.1 with ha|ha
    · exact oneDim_coarse_neighbor_length_of_surviving_leaf P M (M.refines_treeMeet_left N) hM h ha
    · exact oneDim_coarse_neighbor_length_of_surviving_leaf P N (M.refines_treeMeet_right N) hN h ha
  intro a b h
  exact ⟨hbound a b h,hbound b a ⟨h.2.1,h.1,h.2.2.symm⟩⟩

/-- Grading of all active slab meshes passes to the physically reduced end meshes. -/
theorem OneDimSpaceTimeMesh.reducedSpatial_isTwoToOneGraded
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (h : ∀ i, (Q.spatial i).IsTwoToOneGraded)
    (i : Fin Q.time.slabCount) : (Q.reducedSpatial i).IsTwoToOneGraded := by
  unfold OneDimSpaceTimeMesh.reducedSpatial
  split
  · exact OneDimForestMesh.treeMeet_isTwoToOneGraded _ _ (h _) (h _)
  · exact h i

/-- A stopped three-neighbor search overlay has graded active *and* reduced
spatial meshes on each slab, including the final repeated neighbor. -/
theorem OneDimSpaceTimeMesh.neighborOverlay_fine_reduced_isTwoToOneGraded
    (M : OneDimSpaceTimeMesh domain roots tEnd) (h : ∀ i, (M.spatial i).IsTwoToOneGraded)
    (i : Fin M.time.slabCount) :
    (M.neighborOverlayInternal.spatial i).IsTwoToOneGraded ∧
    (M.neighborOverlayInternal.reducedSpatial i).IsTwoToOneGraded := by
  have hf (j : Fin M.time.slabCount) : (M.neighborOverlayInternal.spatial j).IsTwoToOneGraded :=
    OneDimForestMesh.treeJoin_three_isTwoToOneGraded _ _ _ (h _) (h _) (h _)
  exact ⟨hf i,M.neighborOverlayInternal.reducedSpatial_isTwoToOneGraded hf i⟩

end SpaceTimeOptimality.Optimality
