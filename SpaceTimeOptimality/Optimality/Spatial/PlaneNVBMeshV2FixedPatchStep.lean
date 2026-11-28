module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitRefinementEdgeStar
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2FullGeneration
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes

/-! One actual conforming corrected V2 split of a fixed uniform edge patch. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBMeshV2

/-- A patch step bisects exactly the current full physical edge star of an
actual leaf, equal to its fixed uniform-generation patch; the output is an
actual physically conforming corrected V2 mesh. -/
def FixedPatchStep
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M K : PlaneNVBMeshV2 Ω r a) : Prop :=
  ∃ terminal ∈ M.val.leafNodes,
    {other : PlaneNVBNode r |
      other ∈ M.val.refinementEdgeStar terminal} =
        {other : PlaneNVBNode r |
          other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a
              terminal.path.length).leafNodes ∧
            segment ℝ ((a.nodeTriangle terminal).triangle.points 0)
                ((a.nodeTriangle terminal).triangle.points 2) ⊆
              (a.nodeTriangle other).triangle.closedInterior} ∧
      K.val = M.val.splitRefinementEdgeStar terminal

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
