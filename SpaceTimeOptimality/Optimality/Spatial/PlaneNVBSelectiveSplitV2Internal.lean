module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitSelected

/-!
# Simultaneous raw splitting of any finite selected V2 leaf set

This is a proof-only prototype of the structural operation needed for a
matched edge-star patch. It does not claim output conformity.
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBSelectiveSplitV2

/-- The selected split transforms exactly the old leaves in `P` into
their two children and preserves every other old leaf. -/
theorem leafNodes_splitSelected {r : ℕ}
    (P : Finset (PlaneNVBNode r)) (node : PlaneNVBNode r)
    (tree : BinaryTree Unit) :
    node.leafNodes (splitSelected P node tree) =
      (node.leafNodes tree).flatMap fun leaf =>
        if leaf ∈ P then [leaf.child false, leaf.child true] else [leaf] := by
  induction tree generalizing node with
  | nil =>
      by_cases h : node ∈ P
      · simp [splitSelected, PlaneNVBNode.leafNodes, h]
      · simp [splitSelected, PlaneNVBNode.leafNodes, h]
  | node value left right ihLeft ihRight =>
      cases value
      simp [splitSelected, PlaneNVBNode.leafNodes,
        ihLeft, ihRight, List.flatMap_append]

end PlaneNVBSelectiveSplitV2

namespace PlaneNVBRawForestMeshV2

/-- Exact leaf-list semantics of simultaneous raw selection. -/
theorem splitSelected_leafNodes {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (M : PlaneNVBRawForestMeshV2 a)
    (P : Finset (PlaneNVBNode r)) :
    (M.splitSelected P).leafNodes =
      M.leafNodes.flatMap fun leaf =>
        if leaf ∈ P then [leaf.child false, leaf.child true] else [leaf] := by
  let roots := List.finRange r
  have hlist (roots : List (Fin r)) :
      (roots.flatMap fun i =>
        (⟨i, []⟩ : PlaneNVBNode r).leafNodes
          (PlaneNVBSelectiveSplitV2.splitSelected P ⟨i, []⟩ (M.refinement i))) =
        (roots.flatMap fun i =>
          (⟨i, []⟩ : PlaneNVBNode r).leafNodes (M.refinement i)).flatMap
          fun leaf =>
            if leaf ∈ P then [leaf.child false, leaf.child true] else [leaf] := by
    induction roots with
    | nil => rfl
    | cons i rest ih =>
        simpa only [List.flatMap_cons,
          PlaneNVBSelectiveSplitV2.leafNodes_splitSelected,
          List.flatMap_append] using
          congrArg (fun nodes =>
            ((⟨i, []⟩ : PlaneNVBNode r).leafNodes (M.refinement i)).flatMap
              (fun leaf => if leaf ∈ P then
                [leaf.child false, leaf.child true] else [leaf]) ++ nodes) ih
  change (roots.flatMap fun i =>
      (⟨i, []⟩ : PlaneNVBNode r).leafNodes
        (PlaneNVBSelectiveSplitV2.splitSelected P ⟨i, []⟩ (M.refinement i))) =
    (roots.flatMap fun i =>
      (⟨i, []⟩ : PlaneNVBNode r).leafNodes (M.refinement i)).flatMap
      fun leaf => if leaf ∈ P then
        [leaf.child false, leaf.child true] else [leaf]
  exact hlist roots

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
