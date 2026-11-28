module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2FullGeneration
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2TreeInternal

/-!
# Leaf enumeration of full uniform planar V2 forest generations
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Generation zero selects exactly the unsplit initial root histories. -/
theorem fullGeneration_zero_leafNodes
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    (fullGeneration a 0).leafNodes =
      (List.finRange r).map fun i => (⟨i, []⟩ : PlaneNVBNode r) := by
  have h (roots : List (Fin r)) :
      (roots.flatMap fun i => [(⟨i, []⟩ : PlaneNVBNode r)]) =
        roots.map fun i => (⟨i, []⟩ : PlaneNVBNode r) := by
    induction roots with
    | nil => rfl
    | cons i rest ih => simp [ih]
  simpa [fullGeneration, PlaneNVBUniformTree.fullTree, leafNodes, rootTree,
    PlaneNVBRootSplitTree.leafNodes, PlaneNVBNode.leafNodes] using
    h (List.finRange r)

/-- Every next-generation leaf is exactly one child of an old leaf, with
both child bits included. -/
theorem fullGeneration_succ_leafNodes
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (g : ℕ) :
    (fullGeneration a (g + 1)).leafNodes =
      ((fullGeneration a g).leafNodes).flatMap fun node =>
        [node.child false, node.child true] := by
  let roots := List.finRange r
  have hlist (roots : List (Fin r)) :
      (roots.flatMap fun i =>
          (⟨i, []⟩ : PlaneNVBNode r).leafNodes
            (PlaneNVBUniformTree.splitLeaves (PlaneNVBUniformTree.fullTree g))) =
        (roots.flatMap fun i =>
          (⟨i, []⟩ : PlaneNVBNode r).leafNodes
            (PlaneNVBUniformTree.fullTree g)).flatMap fun node =>
              [node.child false, node.child true] := by
    induction roots with
    | nil => rfl
    | cons i rest ih =>
        simpa only [List.flatMap_cons, PlaneNVBUniformTree.leafNodes_splitLeaves,
          List.flatMap_append] using
          congrArg (fun nodes =>
            ((⟨i, []⟩ : PlaneNVBNode r).leafNodes
              (PlaneNVBUniformTree.fullTree g)).flatMap
                (fun node => [node.child false, node.child true]) ++ nodes) ih
  change (roots.flatMap fun i =>
      (⟨i, []⟩ : PlaneNVBNode r).leafNodes
        (PlaneNVBUniformTree.splitLeaves (PlaneNVBUniformTree.fullTree g))) =
    (roots.flatMap fun i =>
      (⟨i, []⟩ : PlaneNVBNode r).leafNodes
        (PlaneNVBUniformTree.fullTree g)).flatMap fun node =>
          [node.child false, node.child true]
  exact hlist roots

/-- Membership in the next generation is exactly membership of a parent
leaf followed by one child bit. -/
theorem mem_fullGeneration_succ_iff
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (g : ℕ) (node : PlaneNVBNode r) :
    node ∈ (fullGeneration a (g + 1)).leafNodes ↔
      ∃ parent ∈ (fullGeneration a g).leafNodes,
        ∃ side : Bool, node = parent.child side := by
  rw [fullGeneration_succ_leafNodes]
  constructor
  · intro h
    obtain ⟨parent, hp, hchild⟩ := List.mem_flatMap.mp h
    simp at hchild
    rcases hchild with hfalse | htrue
    · exact ⟨parent, hp, false, hfalse⟩
    · exact ⟨parent, hp, true, htrue⟩
  · rintro ⟨parent, hp, side, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨parent, hp, ?_⟩
    cases side <;> simp

end PlaneNVBRawForestMeshV2

namespace PlaneNVBInitialV2

/-- A history extension evaluates to the selected child of the old physical
triangle. -/
theorem nodeTriangle_child
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) (side : Bool) :
    a.nodeTriangle (node.child side) =
      (a.nodeTriangle node).selectedChild side := by
  simp [nodeTriangle, PlaneNVBNode.child, TwoDimNVBTriangle.descendant,
    List.foldl_append]

/-- The empty history evaluates to the corresponding corrected root. -/
theorem nodeTriangle_root
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (i : Fin r) :
    a.nodeTriangle ⟨i, []⟩ = a.val i := rfl

end PlaneNVBInitialV2
end SpaceTimeOptimality.Optimality
