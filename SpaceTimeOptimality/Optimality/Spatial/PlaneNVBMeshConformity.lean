module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMesh
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshConformityAnchor

/-!
# Physical face-to-face conformity of planar NVB forest meshes

Conformity is a predicate on the actual leaf cells of an unrestricted raw
forest mesh. It does not restrict the raw finite-tree carrier.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMesh

/-- The raw forest with no root split. -/
def initial {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) : PlaneNVBRawForestMesh a :=
  ⟨fun _ => .nil⟩

private theorem mem_initial_leafNodes {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) (node : PlaneNVBNode r) :
    node ∈ (initial a).leafNodes ↔
      ∃ i : Fin r, node = ⟨i, []⟩ := by
  simp [initial, leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes,
    PlaneNVBNode.leafNodes, List.mem_flatMap]

/-- The compatible initial triangulation is physically conforming. -/
theorem initial_isConforming {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) : (initial a).IsConforming := by
  intro node hnode other hother hne
  obtain ⟨i, rfl⟩ := (mem_initial_leafNodes a node).mp hnode
  obtain ⟨j, rfl⟩ := (mem_initial_leafNodes a other).mp hother
  have hij : i ≠ j := by
    intro h
    subst j
    exact hne rfl
  constructor
  · simpa only [a.nodeTriangle_root] using a.property.2.2.2.1 i j hij
  · simpa only [a.nodeTriangle_root] using a.property.2.2.1 i j hij

end PlaneNVBRawForestMesh
end SpaceTimeOptimality.Optimality
