module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionNeighborClosureInternal

/-! Address the finite physical neighbor enlargement by actual root/path cells.
The source-specific ancestor closure and grading are subsequent geometry steps. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The unique uniform root/path address of one selected physical cell. -/
noncomputable def OneDimForestMesh.gradedCompletionAddress
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (T : {T : SpatialInterval // T ∈ M.gradedCompletionCells}) :
    Fin rootCount.val × List Bool := by
  classical
  let h := M.gradedCompletionCells_uniform T.val T.property
  exact (Classical.choose h, Classical.choose (Classical.choose_spec h))

theorem OneDimForestMesh.gradedCompletionAddress_eq
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (T : {T : SpatialInterval // T ∈ M.gradedCompletionCells}) :
    T.val = domain.oneDimForestCell rootCount
      (M.gradedCompletionAddress T).1 (M.gradedCompletionAddress T).2 := by
  classical
  unfold gradedCompletionAddress
  exact Classical.choose_spec (Classical.choose_spec
    (M.gradedCompletionCells_uniform T.val T.property))

/-- Rootwise finite path sets representing the actual physical enlargement. -/
noncomputable def OneDimForestMesh.gradedCompletionPathSets
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) : Finset (List Bool) := by
  classical
  exact (M.gradedCompletionCells.attach.filter
    (fun T => (M.gradedCompletionAddress T).1 = root)).image
    (fun T => (M.gradedCompletionAddress T).2)

open Classical in
/-- The root/path sets name exactly the physical enlargement, not a larger
ancestor closure or an arbitrary uniform forest. -/
theorem OneDimForestMesh.gradedCompletionPathSets_image
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    (Finset.univ : Finset (Fin rootCount.val)).biUnion (fun root =>
      (M.gradedCompletionPathSets root).image
        (domain.oneDimForestCell rootCount root)) = M.gradedCompletionCells := by
  classical
  ext T
  constructor
  · intro hT
    obtain ⟨root,_,hTroot⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨path,hpath,hcell⟩ := Finset.mem_image.mp hTroot
    obtain ⟨U,hU,hpathU⟩ := Finset.mem_image.mp hpath
    have hroot : (M.gradedCompletionAddress U).1 = root :=
      (Finset.mem_filter.mp hU).2
    have hUmem : U.val ∈ M.gradedCompletionCells := U.property
    have hUeq := M.gradedCompletionAddress_eq U
    have hcellU : domain.oneDimForestCell rootCount root path = U.val := by
      rw [← hpathU, ← hroot]
      exact hUeq.symm
    exact hcell ▸ hcellU ▸ hUmem
  · intro hT
    let U : {T : SpatialInterval // T ∈ M.gradedCompletionCells} := ⟨T,hT⟩
    let root := (M.gradedCompletionAddress U).1
    let path := (M.gradedCompletionAddress U).2
    apply Finset.mem_biUnion.mpr
    refine ⟨root,Finset.mem_univ _,?_⟩
    apply Finset.mem_image.mpr
    refine ⟨path,?_,?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨U,?_,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,rfl⟩
    · exact (M.gradedCompletionAddress_eq U).symm

/-- Every original bisected path is present in its addressed enlargement. -/
theorem OneDimForestMesh.internalPaths_subset_gradedCompletionPathSets
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (root : Fin rootCount.val) :
    OneDimTreeRefines.internalPaths (M.refinement root) ⊆
      M.gradedCompletionPathSets root := by
  classical
  intro path hpath
  let T := domain.oneDimForestCell rootCount root path
  have hcell : T ∈ M.internalCells :=
    (M.mem_internalCells_iff T).mpr ⟨root,path,hpath,rfl⟩
  have hselected : T ∈ M.gradedCompletionCells :=
    M.internalCells_subset_gradedCompletionCells hcell
  let U : {T : SpatialInterval // T ∈ M.gradedCompletionCells} := ⟨T,hselected⟩
  have haddress := M.gradedCompletionAddress_eq U
  have hunique := domain.oneDimForestCell_root_path_injective rootCount haddress.symm
  have hroot : (M.gradedCompletionAddress U).1 = root := hunique.1
  have hpathU : (M.gradedCompletionAddress U).2 = path := hunique.2
  apply Finset.mem_image.mpr
  refine ⟨U,?_,hpathU⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hroot⟩

/-- The exact source enlargement yields a genuine refined finite forest and
the `3#M` physical leaf bound as soon as its pending geometric ancestor
closure is established. This isolates that one source lemma; no grading
conclusion is assumed or inferred here. -/
theorem OneDimForestMesh.exists_gradedCompletionForest_of_ancestorClosed
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (hclosed : ∀ root path, path ∈ M.gradedCompletionPathSets root →
      OneDimTreeRefines.pathAncestors path ⊆ M.gradedCompletionPathSets root) :
    ∃ N : OneDimForestMesh domain rootCount,
      M.StructurallyRefines N ∧
      N.internalCells = M.gradedCompletionCells ∧
      N.cells.length ≤ 3 * M.cells.length := by
  let N := OneDimForestMesh.ofInternalPathSets domain rootCount M.gradedCompletionPathSets
  have hN : N.internalCells = M.gradedCompletionCells := by
    change (OneDimForestMesh.ofInternalPathSets domain rootCount
      M.gradedCompletionPathSets).internalCells = M.gradedCompletionCells
    rw [OneDimForestMesh.ofInternalPathSets_internalCells
      domain rootCount M.gradedCompletionPathSets hclosed]
    exact M.gradedCompletionPathSets_image
  refine ⟨N,?_,hN,M.gradedCompletion_leaf_bound_of_internalCells_eq N hN⟩
  exact M.structurallyRefines_ofInternalPathSets M.gradedCompletionPathSets
    hclosed M.internalPaths_subset_gradedCompletionPathSets

end SpaceTimeOptimality.Optimality
