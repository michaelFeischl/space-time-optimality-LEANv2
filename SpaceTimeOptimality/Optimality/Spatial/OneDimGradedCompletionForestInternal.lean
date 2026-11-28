module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestPathInjectiveInternal

/-! Finite root-tree realization of ancestor-closed midpoint split paths.
The geometric ancestor closure of the physical neighbor enlargement is a
separate source step. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- All split paths on the route from a uniform root to one dyadic cell,
including the cell itself. -/
@[expose] def OneDimTreeRefines.pathAncestors : List Bool → Finset (List Bool)
  | [] => {[]}
  | false :: rest => insert [] ((pathAncestors rest).image (false :: ·))
  | true :: rest => insert [] ((pathAncestors rest).image (true :: ·))

/-- The finite binary tree which bisects exactly one path and its ancestors. -/
def OneDimTreeRefines.pathSpine : List Bool → BinaryTree Unit
  | [] => .node () .nil .nil
  | false :: rest => .node () (pathSpine rest) .nil
  | true :: rest => .node () .nil (pathSpine rest)

theorem OneDimTreeRefines.internalPaths_pathSpine (path : List Bool) :
    internalPaths (pathSpine path) = pathAncestors path := by
  induction path with
  | nil => simp [pathSpine, pathAncestors, internalPaths]
  | cons side rest ih =>
      cases side <;> simp [pathSpine, pathAncestors, internalPaths, ih]

theorem OneDimTreeRefines.mem_pathAncestors_self (path : List Bool) :
    path ∈ pathAncestors path := by
  induction path with
  | nil => simp [pathAncestors]
  | cons side rest ih =>
      cases side <;> simp [pathAncestors, ih]

/-- Merge the path spines for every requested split path. -/
noncomputable def OneDimTreeRefines.treeOfPaths (S : Finset (List Bool)) : BinaryTree Unit :=
  S.toList.foldl (fun A path => join A (pathSpine path)) .nil

private theorem OneDimTreeRefines.internalPaths_fold_spines
    (L : List (List Bool)) (A : BinaryTree Unit) :
    internalPaths (L.foldl (fun B path => join B (pathSpine path)) A) =
      internalPaths A ∪ L.toFinset.biUnion pathAncestors := by
  induction L generalizing A with
  | nil => simp
  | cons path rest ih =>
      rw [List.foldl_cons, ih (join A (pathSpine path)), internalPaths_join,
        internalPaths_pathSpine]
      ext q
      simp [Finset.mem_biUnion]

/-- An arbitrary finite ancestor-closed set of root-tree split paths is
realized exactly, without a bound on path depth or number of splits. -/
theorem OneDimTreeRefines.internalPaths_treeOfPaths_eq
    (S : Finset (List Bool))
    (hclosed : ∀ path ∈ S, pathAncestors path ⊆ S) :
    internalPaths (treeOfPaths S) = S := by
  classical
  unfold treeOfPaths
  rw [internalPaths_fold_spines]
  simp only [internalPaths, Finset.empty_union]
  have hlist : S.toList.toFinset = S := by simp
  rw [hlist]
  ext path
  constructor
  · intro hp
    obtain ⟨q,hq,hpq⟩ := Finset.mem_biUnion.mp hp
    exact hclosed q hq hpq
  · intro hp
    exact Finset.mem_biUnion.mpr ⟨path,hp,mem_pathAncestors_self path⟩

/-- Realize one finite set of requested split paths at each ordered uniform
root. Ancestor closure is imposed by the following correctness theorem. -/
noncomputable def OneDimForestMesh.ofInternalPathSets
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (S : Fin rootCount.val → Finset (List Bool)) :
    OneDimForestMesh domain rootCount :=
  ⟨fun root => OneDimTreeRefines.treeOfPaths (S root)⟩

open Classical in
/-- Exact physical internal cells of the realized finite forest. -/
theorem OneDimForestMesh.ofInternalPathSets_internalCells
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (S : Fin rootCount.val → Finset (List Bool))
    (hclosed : ∀ root path, path ∈ S root →
      OneDimTreeRefines.pathAncestors path ⊆ S root) :
    (OneDimForestMesh.ofInternalPathSets domain rootCount S).internalCells =
      (Finset.univ : Finset (Fin rootCount.val)).biUnion fun root =>
        (S root).image (domain.oneDimForestCell rootCount root) := by
  classical
  simp only [OneDimForestMesh.internalCells, OneDimForestMesh.ofInternalPathSets]
  apply Finset.biUnion_congr rfl
  intro root _
  rw [OneDimTreeRefines.internalPaths_treeOfPaths_eq (S root) (hclosed root)]

/-- Every original split is preserved if its root path is requested in the
constructed ancestor-closed forest. -/
theorem OneDimForestMesh.structurallyRefines_ofInternalPathSets
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (S : Fin rootCount.val → Finset (List Bool))
    (hclosed : ∀ root path, path ∈ S root →
      OneDimTreeRefines.pathAncestors path ⊆ S root)
    (hM : ∀ root,
      OneDimTreeRefines.internalPaths (M.refinement root) ⊆ S root) :
    M.StructurallyRefines (OneDimForestMesh.ofInternalPathSets domain rootCount S) := by
  intro root
  apply (OneDimTreeRefines.iff_internalPaths_subset _ _).mpr
  simpa [OneDimForestMesh.ofInternalPathSets,
    OneDimTreeRefines.internalPaths_treeOfPaths_eq (S := S root) (hclosed root)] using hM root

end SpaceTimeOptimality.Optimality
