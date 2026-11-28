module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesStructural
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayAdmissibleInternal

/-! Physical midpoint refinements on a fixed time grid can be executed as
single spatial splits, including refinements of ungraded interval forests. -/

public section

namespace SpaceTimeOptimality.Optimality

theorem OneDimSpaceTimeMesh.reachable_of_slabwise_refines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (k : {q : ℕ // 2 ≤ q}) (T : TimePartition tEnd)
    (M N : Fin T.slabCount → OneDimForestMesh domain rootCount)
    (href : ∀ i, (M i).Refines (N i)) :
    OneDimSpaceTimeMesh.Reachable k ⟨T, M⟩ ⟨T, N⟩ := by
  classical
  let A := Fin T.slabCount × Fin rootCount.val
  let f (x : A) := (M x.1).refinement x.2
  let g (x : A) := (N x.1).refinement x.2
  let mesh (h : A → BinaryTree Unit) : OneDimSpaceTimeMesh domain rootCount tEnd :=
    ⟨T, fun i => ⟨fun r => h (i,r)⟩⟩
  let part (s : Finset A) (x : A) := if x ∈ s then g x else f x
  have hreach (s : Finset A) : (mesh f).Reachable k (mesh (part s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have heq : part ∅ = f := by funext x; simp [part]
      rw [heq]
      exact Relation.ReflTransGen.refl
    | insert a s ha ih =>
      let changeAt (v : BinaryTree Unit) := fun x : A => if x = a then v else part s x
      have hone (u v : BinaryTree Unit) (huv : OneDimTreeSplit u v) :
          (mesh (changeAt u)).IsOneStep k (mesh (changeAt v)) := by
        left
        refine ⟨rfl, a.1, a.2, ?_, ?_, ?_⟩
        · simpa [mesh, changeAt] using huv
        · intro r hr
          have hne : (a.1, r) ≠ a := fun he => hr (congrArg Prod.snd he)
          simp [mesh, changeAt, hne]
        · intro i hi
          have hne (r : Fin rootCount.val) : (i,r) ≠ a := fun he => hi (congrArg Prod.fst he)
          change (⟨fun r => changeAt v (i,r)⟩ : OneDimForestMesh domain rootCount) =
            ⟨fun r => changeAt u (i,r)⟩
          apply congrArg (fun ts => (⟨ts⟩ : OneDimForestMesh domain rootCount))
          funext r
          simp [mesh, changeAt, hne r]
      have htree : Relation.ReflTransGen OneDimTreeSplit (f a) (g a) :=
        OneDimTreeRefines.iff_reflTransGen_split.mp
          (((M a.1).refines_iff_structurallyRefines (N a.1)).mp (href a.1) a.2)
      have hh := Relation.ReflTransGen.lift (fun v => mesh (changeAt v)) hone _ _ htree
      have hstart : changeAt (f a) = part s := by
        funext x
        by_cases hx : x = a
        · subst x; simp [changeAt, part, ha]
        · simp [changeAt, hx]
      have hfinal : changeAt (g a) = part (insert a s) := by
        funext x
        by_cases hx : x = a
        · subst x; simp [changeAt, part]
        · simp [changeAt, part, hx]
      change (mesh (changeAt (f a))).Reachable k (mesh (changeAt (g a))) at hh
      rw [hstart,hfinal] at hh
      exact ih.trans hh
  have hend : part Finset.univ = g := by funext x; simp [part]
  have h := hreach Finset.univ
  rw [hend] at h
  exact h

/-- The three-neighbor realization is reachable by single spatial splits
from the mesh of stopping forests on the same time tiling. -/
theorem OneDimSpaceTimeMesh.reachable_neighborOverlay
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} (k : {q : ℕ // 2 ≤ q})
    (M : OneDimSpaceTimeMesh domain rootCount tEnd) :
    M.Reachable k M.neighborOverlayInternal := by
  apply reachable_of_slabwise_refines
  intro i
  exact OneDimForestMesh.refines_trans (OneDimForestMesh.refines_treeJoin_right _ _)
    (OneDimForestMesh.refines_treeJoin_left _ _)

end SpaceTimeOptimality.Optimality
