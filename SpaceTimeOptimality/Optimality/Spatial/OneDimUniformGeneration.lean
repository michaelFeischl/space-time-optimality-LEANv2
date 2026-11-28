module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCount
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTwoToOneGraded
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformRootProperties
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMesh

public section

namespace SpaceTimeOptimality.Optimality

theorem oneDimFullGenerationTree_numLeaves (g : ℕ) :
    (oneDimFullGenerationTree g).numLeaves = 2 ^ g := by
  induction g with
  | zero => rfl
  | succ g ih =>
      simp only [oneDimFullGenerationTree, BinaryTree.numLeaves, ih, pow_succ]
      omega

theorem oneDimUniformGenerationMesh_cells_length
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (g : ℕ) :
    (oneDimUniformGenerationMesh domain rootCount g).cells.length =
      rootCount.val * 2 ^ g := by
  rw [OneDimForestMesh.cells_length_eq_sum_numLeaves]
  simp [oneDimUniformGenerationMesh, oneDimFullGenerationTree_numLeaves]

theorem oneDimFullGenerationTree_leafPath_length (g : ℕ) (path : List Bool)
    (hpath : path ∈ OneDimForestMesh.cells.leafPaths (oneDimFullGenerationTree g)) :
    path.length = g := by
  induction g generalizing path with
  | zero =>
      simp [oneDimFullGenerationTree, OneDimForestMesh.cells.leafPaths] at hpath
      simp [hpath]
  | succ g ih =>
      simp only [oneDimFullGenerationTree, OneDimForestMesh.cells.leafPaths,
        List.mem_append, List.mem_map] at hpath
      rcases hpath with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · simp [ih p hp]
      · simp [ih p hp]

theorem SpatialInterval.midpointChild_length (I : SpatialInterval) (side : Bool) :
    (I.midpointChild side).right - (I.midpointChild side).left =
      (I.right - I.left) / 2 := by
  cases side <;> simp [SpatialInterval.midpointChild] <;> ring

theorem SpatialInterval.dyadicDescendant_length (I : SpatialInterval)
    (path : List Bool) :
    (I.dyadicDescendant path).right - (I.dyadicDescendant path).left =
      (I.right - I.left) / (2 : ℝ) ^ path.length := by
  induction path generalizing I with
  | nil => simp [SpatialInterval.dyadicDescendant]
  | cons side rest ih =>
      change ((I.midpointChild side).dyadicDescendant rest).right -
          ((I.midpointChild side).dyadicDescendant rest).left =
        (I.right - I.left) / (2 : ℝ) ^ (side :: rest).length
      rw [ih, I.midpointChild_length]
      simp only [List.length_cons, pow_succ]
      ring

theorem oneDimUniformGenerationMesh_cell_length
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (g : ℕ)
    (c : SpatialInterval)
    (hc : c ∈ (oneDimUniformGenerationMesh domain rootCount g).cells) :
    c.right - c.left =
      ((domain.right - domain.left) / (rootCount.val : ℝ)) / (2 : ℝ) ^ g := by
  simp only [OneDimForestMesh.cells, oneDimUniformGenerationMesh,
    List.mem_flatMap, List.mem_map] at hc
  obtain ⟨root, _, path, hpath, rfl⟩ := hc
  rw [SpatialInterval.oneDimForestCell, SpatialInterval.dyadicDescendant_length,
    oneDimFullGenerationTree_leafPath_length g path hpath,
    domain.uniformRoot_length]

theorem oneDimUniformGenerationMesh_isTwoToOneGraded
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (g : ℕ) :
    (oneDimUniformGenerationMesh domain rootCount g).IsTwoToOneGraded := by
  intro a b hab
  obtain ⟨ha, hb, _⟩ := hab
  have hla := oneDimUniformGenerationMesh_cell_length domain rootCount g a ha
  have hlb := oneDimUniformGenerationMesh_cell_length domain rootCount g b hb
  constructor <;> nlinarith [sub_pos.mpr a.left_lt_right,
    sub_pos.mpr b.left_lt_right]

end SpaceTimeOptimality.Optimality
