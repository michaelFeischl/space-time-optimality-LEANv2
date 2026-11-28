module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2GeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2

/-!
# Unsplit conforming mesh from the corrected planar initial triangulation
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- The raw V2 forest with no root split. -/
def initial {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) : PlaneNVBRawForestMeshV2 a :=
  ⟨fun _ => .nil⟩

private theorem mem_initial_leafNodes {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (node : PlaneNVBNode r) :
    node ∈ (initial a).leafNodes ↔
      ∃ i : Fin r, node = ⟨i, []⟩ := by
  simp [initial, leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes,
    PlaneNVBNode.leafNodes, List.mem_flatMap]

/-- The corrected compatible initial triangulation gives a conforming unsplit raw mesh. -/
theorem initial_isConforming {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) : (initial a).IsConforming := by
  intro node hnode other hother hne
  obtain ⟨i, rfl⟩ := (mem_initial_leafNodes a node).mp hnode
  obtain ⟨j, rfl⟩ := (mem_initial_leafNodes a other).mp hother
  have hij : i ≠ j := by
    intro h
    subst j
    exact hne rfl
  simpa only [PlaneNVBInitialV2.nodeTriangle, TwoDimNVBTriangle.descendant,
    List.foldl_nil] using a.initial_roots_physically_conforming i j hij

end PlaneNVBRawForestMeshV2

/-- The unsplit roots as an element of the V2 conforming mesh subtype. -/
def PlaneNVBMeshV2.initial {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) : PlaneNVBMeshV2 Ω r a :=
  ⟨PlaneNVBRawForestMeshV2.initial a,
    PlaneNVBRawForestMeshV2.initial_isConforming a⟩

end SpaceTimeOptimality.Optimality
