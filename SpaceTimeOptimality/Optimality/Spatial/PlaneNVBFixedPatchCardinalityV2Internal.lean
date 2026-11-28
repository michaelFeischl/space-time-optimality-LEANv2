module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFixedPatchV2IdentityInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2ExhaustiveInternal

/-!
# Planar fixed-patch size from the source-scoped uniform edge-incidence bound

The geometric bound is an explicit input. No project axiom is installed here.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- The source's uniform-generation incidence bound transfers to the
executable terminal patch reached from every actual current mark. -/
theorem exists_terminal_fixed_patch_ncard_le_two_of_bound
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (hbound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node : PlaneNVBNode r) (hnode : node ∈ M.leafNodes) :
    ∃ terminal ∈ M.leafNodes,
      Relation.ReflTransGen (UnmatchedDescent M) node terminal ∧
        ({other : PlaneNVBNode r |
          other ∈ M.refinementEdgeStar terminal}).ncard ≤ 2 := by
  obtain ⟨terminal, hterminal, hreach, hfixed⟩ :=
    exists_terminal_fixed_uniform_star M hM node hnode
  refine ⟨terminal, hterminal, hreach, ?_⟩
  rw [hfixed]
  exact hbound terminal.path.length terminal
    (mem_fullGeneration_leafNodes_of_path_length a terminal)

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
