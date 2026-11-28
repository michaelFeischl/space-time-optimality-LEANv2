module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2UniformOne

/-!
# Structural checks on the full uniform planar V2 generations
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBUniformTree

/-- Every leaf of the generation tree adds exactly one history bit per
generation. -/
theorem mem_leafNodes_fullTree_path_length {r : ℕ} (node : PlaneNVBNode r)
    (g : ℕ) {leaf : PlaneNVBNode r}
    (h : leaf ∈ node.leafNodes (fullTree g)) :
    leaf.path.length = node.path.length + g := by
  induction g generalizing leaf with
  | zero =>
      simp [fullTree, PlaneNVBNode.leafNodes] at h
      subst leaf
      simp
  | succ g ih =>
      rw [fullTree, leafNodes_splitLeaves] at h
      obtain ⟨parent, hp, hchild⟩ := List.mem_flatMap.mp h
      simp at hchild
      rcases hchild with hfalse | htrue
      · subst leaf
        simp [PlaneNVBNode.child, ih hp, Nat.add_assoc]
      · subst leaf
        simp [PlaneNVBNode.child, ih hp, Nat.add_assoc]

end PlaneNVBUniformTree

namespace PlaneNVBRawForestMeshV2

/-- The recursive full-generation carrier agrees definitionally with the
already first simultaneous split. -/
theorem fullGeneration_one_eq_uniformOne
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    fullGeneration a 1 = uniformOne a := rfl

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
