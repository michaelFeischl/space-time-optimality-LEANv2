module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionParentSelectedInternal

/-! Ancestor closure for the exact physical same-generation neighbor set. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem OneDimForestMesh.parent_mem_of_neighbor
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (path : List Bool) (side : Bool)
    (B : SpatialInterval) (hB : B ∈ M.internalCells)
    (hNeighbor : domain.oneDimForestCell rootCount root (path ++ [side]) =
      B.sameLevelLeft ∨ domain.oneDimForestCell rootCount root (path ++ [side]) =
      B.sameLevelRight) :
    domain.oneDimForestCell rootCount root path ∈ M.gradedCompletionCells := by
  classical
  obtain ⟨r,q,hq,hBcell⟩ := (M.mem_internalCells_iff B).mp hB
  have hNeighbor' : domain.oneDimForestCell rootCount root (path ++ [side]) =
      (domain.oneDimForestCell rootCount r q).sameLevelLeft ∨
      domain.oneDimForestCell rootCount root (path ++ [side]) =
      (domain.oneDimForestCell rootCount r q).sameLevelRight := by
    simpa only [← hBcell] using hNeighbor
  have hdepth : q.length = (path ++ [side]).length :=
    domain.sameLevelNeighbor_depth_eq rootCount r root q (path ++ [side]) hNeighbor'
  have hqne : q ≠ [] := by
    intro hzero
    subst q
    simp at hdepth
  let pre := q.dropLast
  let last := q.getLast hqne
  have hqdecomp : pre ++ [last] = q := List.dropLast_append_getLast hqne
  have hpre : pre.length = path.length := by
    have hlen := congrArg List.length hqdecomp
    simp only [List.length_append, List.length_singleton] at hlen hdepth
    omega
  have hparentPath : pre ∈ OneDimTreeRefines.internalPaths (M.refinement r) := by
    apply OneDimTreeRefines.internalPaths_parent (M.refinement r) pre last
    rw [hqdecomp]
    exact hq
  let Bparent := domain.oneDimForestCell rootCount r pre
  have hBparent : Bparent ∈ M.internalCells :=
    (M.mem_internalCells_iff Bparent).mpr ⟨r,pre,hparentPath,rfl⟩
  have hchildren :
      (domain.oneDimForestCell rootCount r (pre ++ [last])).right =
        (domain.oneDimForestCell rootCount root (path ++ [side])).left ∨
      (domain.oneDimForestCell rootCount root (path ++ [side])).right =
        (domain.oneDimForestCell rootCount r (pre ++ [last])).left := by
    rw [hqdecomp, ← hBcell]
    rcases hNeighbor with hleft | hright
    · right
      rw [hleft]
      rfl
    · left
      rw [hright]
      rfl
  have hparents := domain.uniformChildAdjacent_parentEqOrNeighbor rootCount
    r root pre path last side hpre hchildren
  have hUniform : SpatialInterval.IsUniformForestCell domain rootCount
      (domain.oneDimForestCell rootCount root path) := ⟨root,path,rfl⟩
  rcases hparents with heq | hleft | hright
  · have hbase : domain.oneDimForestCell rootCount root path ∈ M.internalCells := by
      simpa only [Bparent, heq] using hBparent
    exact M.internalCells_subset_gradedCompletionCells hbase
  · exact M.sameLevelNeighbor_mem_gradedCompletionCells Bparent _ hBparent
      (Or.inl hleft) hUniform
  · exact M.sameLevelNeighbor_mem_gradedCompletionCells Bparent _ hBparent
      (Or.inr hright) hUniform

/-- Every selected nonroot physical interval has its actual parent selected.
This is the local step in the manuscript's ancestor-closure argument. -/
theorem OneDimForestMesh.gradedCompletionCells_parent_mem
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (path : List Bool) (side : Bool)
    (hSelected : domain.oneDimForestCell rootCount root (path ++ [side]) ∈
      M.gradedCompletionCells) :
    domain.oneDimForestCell rootCount root path ∈ M.gradedCompletionCells := by
  classical
  let T := domain.oneDimForestCell rootCount root (path ++ [side])
  simp only [OneDimForestMesh.gradedCompletionCells, Finset.mem_union] at hSelected
  rcases hSelected with (hbase | hleft) | hright
  · obtain ⟨r,q,hq,hTcell⟩ := (M.mem_internalCells_iff T).mp hbase
    have haddress : r = root ∧ q = path ++ [side] :=
      domain.oneDimForestCell_root_path_injective rootCount hTcell.symm
    obtain ⟨hr,hqeq⟩ := haddress
    subst r
    subst q
    have hparent := OneDimTreeRefines.internalPaths_parent
      (M.refinement root) path side hq
    exact M.internalCells_subset_gradedCompletionCells
      ((M.mem_internalCells_iff _).mpr ⟨root,path,hparent,rfl⟩)
  · obtain ⟨B,hB,hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hleft).1
    exact M.parent_mem_of_neighbor root path side B hB (Or.inl hEq.symm)
  · obtain ⟨B,hB,hEq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hright).1
    exact M.parent_mem_of_neighbor root path side B hB (Or.inr hEq.symm)

/-- Adding one final midpoint choice adds only the selected cell itself to
the ancestor route; every earlier ancestor belongs to the parent route. -/
theorem OneDimTreeRefines.pathAncestors_append_singleton
    (path : List Bool) (side : Bool) :
    pathAncestors (path ++ [side]) =
      insert (path ++ [side]) (pathAncestors path) := by
  induction path with
  | nil =>
      cases side <;> ext q <;> simp [pathAncestors] <;> tauto
  | cons head rest ih =>
      cases head <;>
        simp [pathAncestors, ih, Finset.image_insert,
          Finset.insert_comm]

/-- Every selected physical cell has all its physical ancestors selected. -/
theorem OneDimForestMesh.gradedCompletionCells_ancestors
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (path : List Bool)
    (hSelected : domain.oneDimForestCell rootCount root path ∈
      M.gradedCompletionCells) :
    ∀ ancestor ∈ OneDimTreeRefines.pathAncestors path,
      domain.oneDimForestCell rootCount root ancestor ∈
        M.gradedCompletionCells := by
  revert hSelected
  induction path using List.reverseRecOn with
  | nil =>
      intro hSelected ancestor hancestor
      have heq : ancestor = [] := by simpa [OneDimTreeRefines.pathAncestors] using hancestor
      subst ancestor
      exact hSelected
  | append_singleton pre side ih =>
      intro hSelected
      have hparent := M.gradedCompletionCells_parent_mem root pre side hSelected
      intro ancestor hancestor
      rw [OneDimTreeRefines.pathAncestors_append_singleton] at hancestor
      rcases Finset.mem_insert.mp hancestor with heq | hpre
      · subst ancestor
        exact hSelected
      · exact ih hparent ancestor hpre

/-- The exact rootwise finite path sets of the source enlargement are
ancestor closed, with no extra grading or depth premise. -/
theorem OneDimForestMesh.gradedCompletionPathSets_ancestorClosed
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (path : List Bool)
    (hpath : path ∈ M.gradedCompletionPathSets root) :
    OneDimTreeRefines.pathAncestors path ⊆
      M.gradedCompletionPathSets root := by
  classical
  have hphysical : domain.oneDimForestCell rootCount root path ∈
      M.gradedCompletionCells := by
    rw [← M.gradedCompletionPathSets_image]
    apply Finset.mem_biUnion.mpr
    exact ⟨root,Finset.mem_univ _,Finset.mem_image.mpr ⟨path,hpath,rfl⟩⟩
  intro ancestor hancestor
  have hselected := M.gradedCompletionCells_ancestors root path hphysical ancestor hancestor
  rw [← M.gradedCompletionPathSets_image] at hselected
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hselected
  obtain ⟨q,hq,hqcell⟩ := Finset.mem_image.mp hr
  have haddress := domain.oneDimForestCell_root_path_injective rootCount hqcell
  obtain ⟨hrEq,hqEq⟩ := haddress
  subst r
  subst q
  exact hq

/-- The source's finite neighbor enlargement is realized unconditionally by
an actual refined forest with its exact physical internal cells and the
depth-independent `3#M` leaf budget. Physical grading is a separate theorem. -/
theorem OneDimForestMesh.exists_gradedCompletionForest_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    ∃ N : OneDimForestMesh domain rootCount,
      M.StructurallyRefines N ∧
      N.internalCells = M.gradedCompletionCells ∧
      N.cells.length ≤ 3 * M.cells.length := by
  exact M.exists_gradedCompletionForest_of_ancestorClosed
    (fun root path hpath => M.gradedCompletionPathSets_ancestorClosed root path hpath)

end SpaceTimeOptimality.Optimality
