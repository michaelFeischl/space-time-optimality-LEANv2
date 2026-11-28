module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionAddressInternal

/-! Root/path parent facts for the source's ancestor-closed neighbor enlargement. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The physical parent path is an ancestor in the finite split route. -/
theorem OneDimTreeRefines.mem_pathAncestors_append_singleton
    (path : List Bool) (side : Bool) :
    path ∈ pathAncestors (path ++ [side]) := by
  induction path with
  | nil =>
      cases side <;> simp [pathAncestors]
  | cons head rest ih =>
      cases head <;> simp [pathAncestors, ih]

/-- The parent of every nonroot split node was already bisected in the
original midpoint tree. -/
theorem OneDimTreeRefines.internalPaths_parent
    (A : BinaryTree Unit) (path : List Bool) (side : Bool)
    (hpath : path ++ [side] ∈ internalPaths A) :
    path ∈ internalPaths A :=
  OneDimTreeRefines.pathAncestors_subset_internalPaths A (path ++ [side]) hpath
    (mem_pathAncestors_append_singleton path side)

/-- Translated immediate neighbors have the same physical cell length. -/
theorem SpatialInterval.sameLevelLeft_length (T : SpatialInterval) :
    T.sameLevelLeft.right - T.sameLevelLeft.left = T.right - T.left := by
  simp [SpatialInterval.sameLevelLeft]
  ring

theorem SpatialInterval.sameLevelRight_length (T : SpatialInterval) :
    T.sameLevelRight.right - T.sameLevelRight.left = T.right - T.left := by
  simp [SpatialInterval.sameLevelRight]
  ring

/-- Ordered adjacent intervals of equal length are exactly immediate
same-generation neighbors, so the source's geometric wording matches the
literal finite-set translation operation. -/
theorem SpatialInterval.eq_sameLevelRight_of_adjacent_eq_length
    (I J : SpatialInterval)
    (hadj : I.right = J.left)
    (hlen : J.right - J.left = I.right - I.left) :
    J = I.sameLevelRight := by
  cases I with
  | mk il ir hi =>
      cases J with
      | mk jl jr hj =>
          dsimp at hadj hlen
          have hleft : jl = ir := hadj.symm
          have hright : jr = 2 * ir - il := by linarith only [hadj,hlen]
          subst jl
          subst jr
          rfl

theorem SpatialInterval.eq_sameLevelLeft_of_adjacent_eq_length
    (I J : SpatialInterval)
    (hadj : J.right = I.left)
    (hlen : J.right - J.left = I.right - I.left) :
    J = I.sameLevelLeft := by
  cases I with
  | mk il ir hi =>
      cases J with
      | mk jl jr hj =>
          dsimp at hadj hlen
          have hright : jr = il := hadj
          have hleft : jl = 2 * il - ir := by linarith only [hadj,hlen]
          subst jr
          subst jl
          rfl

/-- For real uniform addresses, a selected immediate neighbor is necessarily
at the same dyadic depth as the original split cell. -/
theorem SpatialInterval.sameLevelNeighbor_depth_eq
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (r s : Fin rootCount.val) (p q : List Bool)
    (hleft : domain.oneDimForestCell rootCount s q =
        (domain.oneDimForestCell rootCount r p).sameLevelLeft ∨
      domain.oneDimForestCell rootCount s q =
        (domain.oneDimForestCell rootCount r p).sameLevelRight) :
    p.length = q.length := by
  apply domain.uniformCell_depth_eq_of_length_eq rootCount r s p q
  rcases hleft with h | h
  · rw [h,SpatialInterval.sameLevelLeft_length]
  · rw [h,SpatialInterval.sameLevelRight_length]

/-- The source's parent-neighbor argument expressed in the exact translated
neighbor operations used by `gradedCompletionCells`. -/
theorem SpatialInterval.uniformChildAdjacent_parentEqOrNeighbor
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (r s : Fin rootCount.val) (p q : List Bool) (sideP sideQ : Bool)
    (hdepth : p.length = q.length)
    (hchild :
      (domain.oneDimForestCell rootCount r (p ++ [sideP])).right =
        (domain.oneDimForestCell rootCount s (q ++ [sideQ])).left ∨
      (domain.oneDimForestCell rootCount s (q ++ [sideQ])).right =
        (domain.oneDimForestCell rootCount r (p ++ [sideP])).left) :
    let I := domain.oneDimForestCell rootCount r p
    let J := domain.oneDimForestCell rootCount s q
    J = I ∨ J = I.sameLevelLeft ∨ J = I.sameLevelRight := by
  intro I J
  have hlen : J.right - J.left = I.right - I.left := by
    have hI := oneDimUniformGenerationMesh_cell_length domain rootCount p.length
      I (domain.oneDimForestCell_mem_uniformGeneration rootCount r p)
    have hJ := oneDimUniformGenerationMesh_cell_length domain rootCount q.length
      J (domain.oneDimForestCell_mem_uniformGeneration rootCount s q)
    rw [hI,hJ]
    rw [hdepth]
  have hparent := domain.uniformChildAdjacent_parentAdjacent rootCount r s p q
    sideP sideQ hdepth hchild
  rcases hparent with heq | hright | hleft
  · exact Or.inl heq.symm
  · exact Or.inr (Or.inr (I.eq_sameLevelRight_of_adjacent_eq_length J hright hlen))
  · exact Or.inr (Or.inl (I.eq_sameLevelLeft_of_adjacent_eq_length J hleft hlen))

end SpaceTimeOptimality.Optimality
