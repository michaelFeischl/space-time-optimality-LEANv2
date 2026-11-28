module

public import SpaceTimeOptimality.Optimality.Spatial.HDRawForestMeshCarrier
public import SpaceTimeOptimality.Optimality.Spatial.HDInitialEvalNode
public import Mathlib.Data.Finset.Basic

/-! Finite reachable leaves and physical conformity in one fixed tagged forest. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Exact root-to-leaf Boolean histories of a finite full binary split tree.
`false` chooses the published left child and `true` the right child. -/
def HDTreeLeafPaths : BinaryTree Unit → List (List Bool)
  | .nil => [[]]
  | .node _ left right =>
      (HDTreeLeafPaths left).map (false :: ·) ++
      (HDTreeLeafPaths right).map (true :: ·)

/-- Every finite split tree has at least one reachable leaf address. -/
theorem HDTreeLeafPaths_nonempty (tree : BinaryTree Unit) :
    ∃ path, path ∈ HDTreeLeafPaths tree := by
  induction tree with
  | nil => exact ⟨[], by simp [HDTreeLeafPaths]⟩
  | node _ left right hleft _ =>
      obtain ⟨path, hpath⟩ := hleft
      exact ⟨false :: path, by simp [HDTreeLeafPaths, hpath]⟩

namespace HDRawForestMesh

/-- The finite set of root-and-history identities of all actual leaves. -/
def leafNodes {n r : ℕ} {Ω : Set (HDPoint n)} {F : HDInitial n r Ω}
    (M : HDRawForestMesh F) : Finset (HDNode r) :=
  Finset.univ.biUnion fun i : Fin r =>
    ((HDTreeLeafPaths (M.refinement i)).toFinset).image
      (fun path => HDNode.mk i path)

/-- A genuine conforming finite mesh: its physical closed simplices cover the
closed domain, and distinct leaves meet exactly in their common simplicial face. -/
def IsConforming {n r : ℕ} {Ω : Set (HDPoint n)} {F : HDInitial n r Ω}
    (M : HDRawForestMesh F) : Prop :=
  (⋃ node ∈ M.leafNodes, (F.evalNode node).simplex.closedInterior) = closure Ω ∧
  ∀ node ∈ M.leafNodes, ∀ other ∈ M.leafNodes, node ≠ other →
    (F.evalNode node).simplex.closedInterior ≠
      (F.evalNode other).simplex.closedInterior ∧
    (F.evalNode node).simplex.closedInterior ∩
      (F.evalNode other).simplex.closedInterior =
      convexHull ℝ
        (Set.range (F.evalNode node).simplex.points ∩
         Set.range (F.evalNode other).simplex.points)

/-- Physical cells of a conforming leaf mesh identify their forest leaves.
This prevents double counting an equal cell under two histories. -/
theorem IsConforming.cell_injective_on_leaves
    {n r : ℕ} {Ω : Set (HDPoint n)} {F : HDInitial n r Ω}
    {M : HDRawForestMesh F} (hM : M.IsConforming)
    {node other : HDNode r}
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (heq : (F.evalNode node).simplex.closedInterior =
      (F.evalNode other).simplex.closedInterior) : node = other := by
  by_contra hne
  exact (hM.2 node hnode other hother hne).1 heq

/-- Every finite raw forest selection contains a physical leaf above each root. -/
theorem exists_leaf_above_root {n r : ℕ} {Ω : Set (HDPoint n)}
    {F : HDInitial n r Ω} (M : HDRawForestMesh F) (i : Fin r) :
    ∃ node ∈ M.leafNodes, node.root = i := by
  obtain ⟨path, hpath⟩ :=
    HDTreeLeafPaths_nonempty (M.refinement i)
  refine ⟨⟨i, path⟩, ?_, rfl⟩
  unfold leafNodes
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    List.mem_toFinset]
  exact ⟨i, path, hpath, rfl⟩

end HDRawForestMesh

/-- Source-admissible conforming finite leaf selections from the common forest.
No patch, overlay, generation, shape estimate, or solver property is a field. -/
def HDConformingLeafMesh {n r : ℕ} {Ω : Set (HDPoint n)}
    (F : HDInitial n r Ω) : Type :=
  {M : HDRawForestMesh F // M.IsConforming}

end SpaceTimeOptimality.Optimality
