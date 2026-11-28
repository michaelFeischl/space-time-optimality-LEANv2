module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionForestInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshDisjoint
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGeneration

/-! Two bounded pieces of the source's parent-neighbor argument. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The original finite root tree's internal paths already contain every
ancestor of each bisected node. -/
theorem OneDimTreeRefines.pathAncestors_subset_internalPaths
    (A : BinaryTree Unit) (path : List Bool)
    (hpath : path ∈ internalPaths A) :
    pathAncestors path ⊆ internalPaths A := by
  induction A generalizing path with
  | nil => simp [internalPaths] at hpath
  | node value left right ihLeft ihRight =>
      cases value
      cases path with
      | nil =>
          intro q hq
          simp [pathAncestors] at hq
          subst q
          exact mem_internalPaths_node_root left right
      | cons side rest =>
          cases side with
          | false =>
              have hr := (mem_internalPaths_node_false left right rest).mp hpath
              intro q hq
              simp only [pathAncestors, Finset.mem_insert,
                Finset.mem_image] at hq
              rcases hq with rfl | ⟨r,hrq,rfl⟩
              · exact mem_internalPaths_node_root left right
              · exact (mem_internalPaths_node_false left right r).mpr
                  (ihLeft rest hr hrq)
          | true =>
              have hr := (mem_internalPaths_node_true left right rest).mp hpath
              intro q hq
              simp only [pathAncestors, Finset.mem_insert,
                Finset.mem_image] at hq
              rcases hq with rfl | ⟨r,hrq,rfl⟩
              · exact mem_internalPaths_node_root left right
              · exact (mem_internalPaths_node_true left right r).mpr
                  (ihRight rest hr hrq)

/-- If two same-level dyadic parents have disjoint interiors, adjacent
children force the parents themselves to share their boundary, unless they
are the same parent. The uniform grid supplies the disjoint-interior premise
at the eventual use site. -/
theorem SpatialInterval.midpointChildren_adjacent_parent
    (I J : SpatialInterval) (sideI sideJ : Bool)
    (hchild : (I.midpointChild sideI).right = (J.midpointChild sideJ).left ∨
      (J.midpointChild sideJ).right = (I.midpointChild sideI).left)
    (hparent : I = J ∨ I.right ≤ J.left ∨ J.right ≤ I.left) :
    I = J ∨ I.right = J.left ∨ J.right = I.left := by
  rcases hparent with hEq | hIJ | hJI
  · exact Or.inl hEq
  · have hI := I.midpointChild_inside sideI
    have hJ := J.midpointChild_inside sideJ
    have hpI := (I.midpointChild sideI).left_lt_right
    have hpJ := (J.midpointChild sideJ).left_lt_right
    rcases hchild with h | h
    · exact Or.inr (Or.inl (by linarith only [hI.2,hJ.1,hIJ,h]))
    · exfalso
      linarith only [hI.1,hI.2,hJ.1,hJ.2,hIJ,h,hpI,hpJ]
  · have hI := I.midpointChild_inside sideI
    have hJ := J.midpointChild_inside sideJ
    have hpI := (I.midpointChild sideI).left_lt_right
    have hpJ := (J.midpointChild sideJ).left_lt_right
    rcases hchild with h | h
    · exfalso
      linarith only [hI.1,hI.2,hJ.1,hJ.2,hJI,h,hpI,hpJ]
    · exact Or.inr (Or.inr (by linarith only [hI.1,hJ.2,hJI,h]))

/-- Every Boolean path of length `g` is a leaf of the full depth-`g` tree. -/
theorem oneDimFullGenerationTree_mem_leafPath_of_length
    (g : ℕ) (path : List Bool) (hpath : path.length = g) :
    path ∈ OneDimForestMesh.cells.leafPaths (oneDimFullGenerationTree g) := by
  induction g generalizing path with
  | zero =>
      have hp : path = [] := List.length_eq_zero_iff.mp hpath
      subst path
      simp [oneDimFullGenerationTree, OneDimForestMesh.cells.leafPaths]
  | succ g ih =>
      cases path with
      | nil => simp at hpath
      | cons side rest =>
          have hr : rest.length = g := by simpa using hpath
          cases side <;>
            simp [oneDimFullGenerationTree, OneDimForestMesh.cells.leafPaths,
              ih rest hr]

/-- Any two physical cells from the same full uniform generation are equal
or have ordered disjoint interiors. -/
theorem SpatialInterval.uniformCells_eq_or_separated
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (g : ℕ) (I J : SpatialInterval)
    (hI : I ∈ (oneDimUniformGenerationMesh domain rootCount g).cells)
    (hJ : J ∈ (oneDimUniformGenerationMesh domain rootCount g).cells) :
    I = J ∨ I.right ≤ J.left ∨ J.right ≤ I.left := by
  by_cases hEq : I = J
  · exact Or.inl hEq
  · right
    by_contra h
    push Not at h
    rcases h with ⟨hIJ, hJI⟩
    let x := (max I.left J.left + min I.right J.right) / 2
    have hsep : max I.left J.left < min I.right J.right := by
      apply lt_min
      · exact max_lt (I.left_lt_right) hIJ
      · exact max_lt hJI (J.left_lt_right)
    have hmiddle : max I.left J.left < x ∧ x < min I.right J.right := by
      dsimp [x]
      constructor <;> linarith
    have hxI : x ∈ Set.Ioo I.left I.right := by
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hmiddle.1,
        lt_of_lt_of_le hmiddle.2 (min_le_left _ _)⟩
    have hxJ : x ∈ Set.Ioo J.left J.right := by
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hmiddle.1,
        lt_of_lt_of_le hmiddle.2 (min_le_right _ _)⟩
    exact (oneDimUniformGenerationMesh domain rootCount g).cells_interior_disjoint
      I J hI hJ hEq x hxI hxJ

/-- A root/path address is a leaf of the full uniform generation at its
path length, independently of the current adaptive forest. -/
theorem SpatialInterval.oneDimForestCell_mem_uniformGeneration
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (root : Fin rootCount.val) (path : List Bool) :
    domain.oneDimForestCell rootCount root path ∈
      (oneDimUniformGenerationMesh domain rootCount path.length).cells := by
  simp only [OneDimForestMesh.cells, oneDimUniformGenerationMesh,
    List.mem_flatMap, List.mem_map]
  exact ⟨root, List.mem_finRange root,
    path, oneDimFullGenerationTree_mem_leafPath_of_length _ _ rfl, rfl⟩

/-- Equal physical lengths in the common uniform-root forest force equal
dyadic generations, even when the two cells lie under different roots. -/
theorem SpatialInterval.uniformCell_depth_eq_of_length_eq
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (r s : Fin rootCount.val) (p q : List Bool)
    (h : (domain.oneDimForestCell rootCount r p).right -
        (domain.oneDimForestCell rootCount r p).left =
      (domain.oneDimForestCell rootCount s q).right -
        (domain.oneDimForestCell rootCount s q).left) :
    p.length = q.length := by
  have hp := oneDimUniformGenerationMesh_cell_length domain rootCount p.length
    _ (domain.oneDimForestCell_mem_uniformGeneration rootCount r p)
  have hq := oneDimUniformGenerationMesh_cell_length domain rootCount q.length
    _ (domain.oneDimForestCell_mem_uniformGeneration rootCount s q)
  rw [hp, hq] at h
  have hb : 0 < (domain.right - domain.left) / (rootCount.val : ℝ) := by
    apply div_pos (sub_pos.mpr domain.left_lt_right)
    exact_mod_cast rootCount.property
  have hpp : 0 < (2 : ℝ) ^ p.length := pow_pos (by norm_num) _
  have hqq : 0 < (2 : ℝ) ^ q.length := pow_pos (by norm_num) _
  have hcross := (div_eq_div_iff hpp.ne' hqq.ne').mp h
  have heq : (2 : ℝ) ^ p.length = (2 : ℝ) ^ q.length := by
    nlinarith only [hcross, hb]
  exact (pow_right_injective₀ (by norm_num) (by norm_num)) heq

/-- The parent of a physical root/path cell is its prefix address. -/
theorem SpatialInterval.oneDimForestCell_append_singleton
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (root : Fin rootCount.val) (path : List Bool) (side : Bool) :
    domain.oneDimForestCell rootCount root (path ++ [side]) =
      (domain.oneDimForestCell rootCount root path).midpointChild side := by
  simp [SpatialInterval.oneDimForestCell, SpatialInterval.dyadicDescendant,
    List.foldl_append]

/-- Source parent-neighbor step for actual same-generation root/path cells,
including neighbors across distinct ordered roots. -/
theorem SpatialInterval.uniformChildAdjacent_parentAdjacent
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (rootI rootJ : Fin rootCount.val) (pathI pathJ : List Bool)
    (sideI sideJ : Bool) (hdepth : pathI.length = pathJ.length)
    (hchild :
      (domain.oneDimForestCell rootCount rootI (pathI ++ [sideI])).right =
        (domain.oneDimForestCell rootCount rootJ (pathJ ++ [sideJ])).left ∨
      (domain.oneDimForestCell rootCount rootJ (pathJ ++ [sideJ])).right =
        (domain.oneDimForestCell rootCount rootI (pathI ++ [sideI])).left) :
    domain.oneDimForestCell rootCount rootI pathI =
        domain.oneDimForestCell rootCount rootJ pathJ ∨
      (domain.oneDimForestCell rootCount rootI pathI).right =
        (domain.oneDimForestCell rootCount rootJ pathJ).left ∨
      (domain.oneDimForestCell rootCount rootJ pathJ).right =
        (domain.oneDimForestCell rootCount rootI pathI).left := by
  let I := domain.oneDimForestCell rootCount rootI pathI
  let J := domain.oneDimForestCell rootCount rootJ pathJ
  have hI : I ∈ (oneDimUniformGenerationMesh domain rootCount pathI.length).cells :=
    domain.oneDimForestCell_mem_uniformGeneration rootCount rootI pathI
  have hJ : J ∈ (oneDimUniformGenerationMesh domain rootCount pathI.length).cells := by
    simpa only [hdepth] using
      (domain.oneDimForestCell_mem_uniformGeneration rootCount rootJ pathJ)
  have hsep := domain.uniformCells_eq_or_separated rootCount pathI.length I J hI hJ
  apply SpatialInterval.midpointChildren_adjacent_parent I J sideI sideJ _ hsep
  simpa only [I, J, domain.oneDimForestCell_append_singleton] using hchild

/-- Every requested cell of the physical neighbor enlargement has a genuine
uniform root/path address; the filters exclude translations outside the
underlying midpoint forest. -/
theorem OneDimForestMesh.gradedCompletionCells_uniform
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (T : SpatialInterval)
    (hT : T ∈ M.gradedCompletionCells) :
    SpatialInterval.IsUniformForestCell domain rootCount T := by
  classical
  simp only [OneDimForestMesh.gradedCompletionCells, Finset.mem_union] at hT
  rcases hT with (hbase | hleft) | hright
  · obtain ⟨root,path,_,hEq⟩ := (M.mem_internalCells_iff T).mp hbase
    exact ⟨root,path,hEq⟩
  · exact (Finset.mem_filter.mp hleft).2
  · exact (Finset.mem_filter.mp hright).2

end SpaceTimeOptimality.Optimality
