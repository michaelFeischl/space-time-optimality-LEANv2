module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionAncestorClosureInternal

/-! The first physical leaf obstruction for the source's two-to-one
graded-completion argument. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A finite binary tree never lists the same path as both a leaf and a
bisected node. -/
theorem OneDimTreeRefines.not_internalPath_of_leafPath
    (A : BinaryTree Unit) (path : List Bool)
    (hpath : path ∈ OneDimForestMesh.cells.leafPaths A) :
    path ∉ internalPaths A := by
  induction A generalizing path with
  | nil =>
      have hp : path = [] := by
        simpa [OneDimForestMesh.cells.leafPaths] using hpath
      subst path
      simp [internalPaths]
  | node _ left right ihLeft ihRight =>
      simp only [OneDimForestMesh.cells.leafPaths,
        List.mem_append, List.mem_map] at hpath
      rcases hpath with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
      · exact fun h => ihLeft q hq
          ((mem_internalPaths_node_false left right q).mp h)
      · exact fun h => ihRight q hq
          ((mem_internalPaths_node_true left right q).mp h)

/-- A strict ancestor of a listed leaf is a bisected path. The suffix
contains at least the first child choice below the ancestor. -/
theorem OneDimTreeRefines.internalPath_of_leafPath_strict_prefix
    (A : BinaryTree Unit) (pre post : List Bool) (side : Bool)
    (hleaf : pre ++ side :: post ∈ OneDimForestMesh.cells.leafPaths A) :
    pre ∈ internalPaths A := by
  induction A generalizing pre with
  | nil =>
      simp [OneDimForestMesh.cells.leafPaths] at hleaf
  | node _ left right ihLeft ihRight =>
      cases pre with
      | nil => exact mem_internalPaths_node_root left right
      | cons head rest =>
          cases head with
          | false =>
              have hchild : rest ++ side :: post ∈
                  OneDimForestMesh.cells.leafPaths left := by
                simpa [OneDimForestMesh.cells.leafPaths] using hleaf
              exact (mem_internalPaths_node_false left right rest).mpr
                (ihLeft rest hchild)
          | true =>
              have hchild : rest ++ side :: post ∈
                  OneDimForestMesh.cells.leafPaths right := by
                simpa [OneDimForestMesh.cells.leafPaths] using hleaf
              exact (mem_internalPaths_node_true left right rest).mpr
                (ihRight rest hchild)

/-- Every strict physical ancestor of an actual listed leaf is an internal
cell of that very forest. This applies at the level immediately above a
hypothetically too-fine neighbor. -/
theorem OneDimForestMesh.internalCell_of_leaf_strict_prefix
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (pre post : List Bool) (side : Bool)
    (hleaf : domain.oneDimForestCell rootCount root (pre ++ side :: post) ∈ N.cells) :
    domain.oneDimForestCell rootCount root pre ∈ N.internalCells := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hleaf
  obtain ⟨path,hpath,hcell⟩ := List.mem_map.mp hr
  have haddress : r = root ∧ path = pre ++ side :: post :=
    domain.oneDimForestCell_root_path_injective rootCount (by simpa using hcell)
  obtain ⟨hrEq,hpathEq⟩ := haddress
  subst r
  subst path
  exact (N.mem_internalCells_iff _).mpr
    ⟨root,pre,OneDimTreeRefines.internalPath_of_leafPath_strict_prefix
      (N.refinement root) pre post side hpath,rfl⟩

/-- At every depth strictly before an actual physical leaf, its uniform
ancestor is an internal cell of the same forest. -/
theorem OneDimForestMesh.internalCell_of_leaf_take
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (path : List Bool) (j : ℕ)
    (hdepth : j < path.length)
    (hleaf : domain.oneDimForestCell rootCount root path ∈ N.cells) :
    domain.oneDimForestCell rootCount root (path.take j) ∈ N.internalCells := by
  have hdrop : path.drop j ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    simp at hlen
    omega
  cases hs : path.drop j with
  | nil => exact False.elim (hdrop hs)
  | cons side post =>
      have hpathEq : path = path.take j ++ side :: post := by
        simpa only [hs] using (List.take_append_drop j path).symm
      have hleaf' : domain.oneDimForestCell rootCount root
          (path.take j ++ side :: post) ∈ N.cells := by
        rw [← hpathEq]
        exact hleaf
      exact N.internalCell_of_leaf_strict_prefix root (path.take j) post side hleaf'

/-- If an original midpoint child is bisected, its actual physical parent
was already bisected in the original forest. -/
theorem OneDimForestMesh.internalCell_parent_of_midpointChild
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (root : Fin rootCount.val) (path : List Bool) (side : Bool)
    (hchild : (domain.oneDimForestCell rootCount root path).midpointChild side ∈
      M.internalCells) :
    domain.oneDimForestCell rootCount root path ∈ M.internalCells := by
  let B := (domain.oneDimForestCell rootCount root path).midpointChild side
  obtain ⟨r,q,hq,hB⟩ := (M.mem_internalCells_iff B).mp hchild
  have haddress : r = root ∧ q = path ++ [side] := by
    apply domain.oneDimForestCell_root_path_injective rootCount
    calc
      domain.oneDimForestCell rootCount r q = B := hB.symm
      _ = domain.oneDimForestCell rootCount root (path ++ [side]) := by
        simpa only [B] using
          (domain.oneDimForestCell_append_singleton rootCount root path side).symm
  obtain ⟨hrEq,hqEq⟩ := haddress
  subst r
  subst q
  have hparent := OneDimTreeRefines.internalPaths_parent
    (M.refinement root) path side hq
  exact (M.mem_internalCells_iff _).mpr ⟨root,path,hparent,rfl⟩

private theorem SpatialInterval.eq_of_endpoints (A B : SpatialInterval)
    (hl : A.left = B.left) (hr : A.right = B.right) : A = B := by
  cases A with
  | mk al ar ha =>
      cases B with
      | mk bl br hb =>
          dsimp at hl hr
          subst bl
          subst br
          rfl

/-- The two immediate same-generation neighbors of the first child on the
fine side of an equal-length interface are exactly the touching child of
the coarse-side cell and the sibling on the fine side. -/
theorem SpatialInterval.firstChild_neighbors_at_interface
    (I J : SpatialInterval)
    (hadj : I.right = J.left)
    (hlen : I.right - I.left = J.right - J.left) :
    (J.midpointChild false).sameLevelLeft = I.midpointChild true ∧
      (J.midpointChild false).sameLevelRight = J.midpointChild true := by
  constructor
  · apply SpatialInterval.eq_of_endpoints
    · simp [SpatialInterval.sameLevelLeft, SpatialInterval.midpointChild]
      linarith
    · simp [SpatialInterval.sameLevelLeft, SpatialInterval.midpointChild]
      linarith
  · apply SpatialInterval.eq_of_endpoints
    · simp [SpatialInterval.sameLevelRight, SpatialInterval.midpointChild]
    · simp [SpatialInterval.sameLevelRight, SpatialInterval.midpointChild]
      linarith

private theorem SpatialInterval.sameLevelLeft_right (T : SpatialInterval) :
    T.sameLevelLeft.sameLevelRight = T := by
  apply SpatialInterval.eq_of_endpoints
  · rfl
  · simp [SpatialInterval.sameLevelLeft, SpatialInterval.sameLevelRight]

private theorem SpatialInterval.sameLevelRight_left (T : SpatialInterval) :
    T.sameLevelRight.sameLevelLeft = T := by
  apply SpatialInterval.eq_of_endpoints
  · simp [SpatialInterval.sameLevelLeft, SpatialInterval.sameLevelRight]
  · rfl

/-- The source's local selection propagation across an equal-length
interface. If the fine-side boundary half-cell is in the exact enlarged
internal set, then its touching coarse-side parent is selected too. -/
theorem OneDimForestMesh.firstChild_selected_forces_left
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (I J : SpatialInterval)
    (hI : SpatialInterval.IsUniformForestCell domain rootCount I)
    (hJ : SpatialInterval.IsUniformForestCell domain rootCount J)
    (hadj : I.right = J.left)
    (hlen : I.right - I.left = J.right - J.left)
    (hC : J.midpointChild false ∈ M.gradedCompletionCells) :
    I ∈ M.gradedCompletionCells := by
  classical
  obtain ⟨rI,pI,hIeq⟩ := hI
  obtain ⟨rJ,pJ,hJeq⟩ := hJ
  have hIuniform : SpatialInterval.IsUniformForestCell domain rootCount I :=
    ⟨rI,pI,hIeq⟩
  have hIleft : I = J.sameLevelLeft :=
    J.eq_sameLevelLeft_of_adjacent_eq_length I hadj hlen
  have hfirst := I.firstChild_neighbors_at_interface J hadj hlen
  have hJparent (side : Bool) (hchild : J.midpointChild side ∈ M.internalCells) :
      J ∈ M.internalCells := by
    rw [hJeq] at hchild ⊢
    exact M.internalCell_parent_of_midpointChild rJ pJ side hchild
  have hIparent (hchild : I.midpointChild true ∈ M.internalCells) :
      I ∈ M.internalCells := by
    rw [hIeq] at hchild ⊢
    exact M.internalCell_parent_of_midpointChild rI pI true hchild
  have hJneighbor (hJbase : J ∈ M.internalCells) :
      I ∈ M.gradedCompletionCells :=
    M.sameLevelNeighbor_mem_gradedCompletionCells J I hJbase
      (Or.inl hIleft) hIuniform
  simp only [OneDimForestMesh.gradedCompletionCells, Finset.mem_union] at hC
  rcases hC with (hbase | hleft) | hright
  · exact hJneighbor (hJparent false hbase)
  · obtain ⟨B,hBcell,hBC⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hleft).1
    have hBeq : B = (J.midpointChild false).sameLevelRight := by
      calc
        B = B.sameLevelLeft.sameLevelRight := (B.sameLevelLeft_right).symm
        _ = (J.midpointChild false).sameLevelRight := congrArg _ hBC
    rw [hBeq,hfirst.2] at hBcell
    exact hJneighbor (hJparent true hBcell)
  · obtain ⟨B,hBcell,hBC⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hright).1
    have hBeq : B = (J.midpointChild false).sameLevelLeft := by
      calc
        B = B.sameLevelRight.sameLevelLeft := (B.sameLevelRight_left).symm
        _ = (J.midpointChild false).sameLevelLeft := congrArg _ hBC
    rw [hBeq,hfirst.1] at hBcell
    exact M.internalCells_subset_gradedCompletionCells (hIparent hBcell)

/-- A physical leaf of the actual forest is never itself one of its
bisected physical cells, including across different uniform roots. -/
theorem OneDimForestMesh.not_internalCell_of_mem_cells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount) (T : SpatialInterval)
    (hT : T ∈ N.cells) : T ∉ N.internalCells := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hT
  obtain ⟨p,hp,hpT⟩ := List.mem_map.mp hr
  intro hinternal
  obtain ⟨s,q,hq,hqT⟩ := (N.mem_internalCells_iff T).mp hinternal
  have haddress : r = s ∧ p = q := by
    apply domain.oneDimForestCell_root_path_injective rootCount
    calc
      domain.oneDimForestCell rootCount r p = T := hpT
      _ = domain.oneDimForestCell rootCount s q := hqT
  obtain ⟨rfl,rfl⟩ := haddress
  exact (OneDimTreeRefines.not_internalPath_of_leafPath
    (N.refinement r) p hp) hq

/-- Any physical leaf of the constructed enlargement is excluded from its
exact selected set of original bisected nodes and their immediate neighbors.
This is the contradiction consumed by the source's adjacent-level proof. -/
theorem OneDimForestMesh.gradedCompletion_leaf_not_selected
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hCells : N.internalCells = M.gradedCompletionCells)
    (T : SpatialInterval) (hT : T ∈ N.cells) :
    T ∉ M.gradedCompletionCells := by
  rw [← hCells]
  exact N.not_internalCell_of_mem_cells T hT

/-- In the exact constructed forest, no leaf can be an original bisected
cell or either of its existing same-generation neighbors. This packages the
contradiction used after the source's adjacent-depth geometry. -/
theorem OneDimForestMesh.gradedCompletion_leaf_not_original_or_neighbor
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hCells : N.internalCells = M.gradedCompletionCells)
    (T : SpatialInterval) (hT : T ∈ N.cells)
    (B : SpatialInterval) (hB : B ∈ M.internalCells) :
    T ≠ B ∧ T ≠ B.sameLevelLeft ∧ T ≠ B.sameLevelRight := by
  have hnot := M.gradedCompletion_leaf_not_selected N hCells T hT
  obtain ⟨root,_,hr⟩ := List.mem_flatMap.mp hT
  obtain ⟨path,_,hpathT⟩ := List.mem_map.mp hr
  have hUniform : SpatialInterval.IsUniformForestCell domain rootCount T :=
    ⟨root,path,hpathT.symm⟩
  refine ⟨?_,?_,?_⟩
  · intro hEq
    have hTinternal : T ∈ M.internalCells := by simpa [hEq] using hB
    exact hnot (M.internalCells_subset_gradedCompletionCells hTinternal)
  · intro hEq
    exact hnot (M.sameLevelNeighbor_mem_gradedCompletionCells B T hB
      (Or.inl hEq) hUniform)
  · intro hEq
    exact hnot (M.sameLevelNeighbor_mem_gradedCompletionCells B T hB
      (Or.inr hEq) hUniform)

end SpaceTimeOptimality.Optimality
