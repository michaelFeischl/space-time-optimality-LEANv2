module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMesh
public import SpaceTimeOptimality.Optimality.Spatial.TwoDimNVBChildIntersection

/-!
# Initial planar mesh and one full NVB generation

The initial forest is a conforming mesh by its root conditions. One
uniform generation is represented without an additional conformity premise;
the cross-root geometric conformity theorem is a separate obligation.
-/

public section

namespace SpaceTimeOptimality.Optimality

namespace PlaneNVBMesh

/-- The unsplit tagged initial triangulation as a physical conforming mesh. -/
def initial {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) : PlaneNVBMesh Ω r a :=
  ⟨PlaneNVBRawForestMesh.initial a,
    PlaneNVBRawForestMesh.initial_isConforming a⟩

end PlaneNVBMesh

namespace PlaneNVBRawForestMesh

/-- One simultaneous split of every initial tagged planar root. -/
def uniformOne {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) : PlaneNVBRawForestMesh a :=
  ⟨fun _ => .node () .nil .nil⟩

/-- The first uniform generation contains exactly two ordered child histories per root. -/
theorem uniformOne_leafNodes {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) :
    (uniformOne a).leafNodes =
      (List.finRange r).flatMap fun i =>
        [⟨i, [false]⟩, ⟨i, [true]⟩] := by
  simp [uniformOne, leafNodes, rootTree, PlaneNVBRootSplitTree.leafNodes,
    PlaneNVBNode.leafNodes, PlaneNVBNode.child]

/-- The first uniform generation still covers the same closed physical domain. -/
theorem uniformOne_closed_cells_cover {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitial Ω r) :
    (Set.iUnion fun node => Set.iUnion fun (_ : node ∈ (uniformOne a).leafNodes) =>
      (a.nodeTriangle node).triangle.closedInterior) =
      closure Ω :=
  (uniformOne a).leafNodes_closed_cells_cover

end PlaneNVBRawForestMesh

end SpaceTimeOptimality.Optimality
