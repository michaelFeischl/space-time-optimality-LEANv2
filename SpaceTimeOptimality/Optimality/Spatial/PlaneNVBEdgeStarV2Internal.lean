module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2Conformity
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2LeafNodes
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeTriangleV2
public import Mathlib.Analysis.Convex.Combination

/-!
# Finite physical refinement-edge stars in a corrected planar V2 mesh

These are current-leaf incidence facts. The source's matched fixed-patch
completion and coarser-neighbor descent remain separate geometric theorems.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- The actual refinement edge of any evaluated V2 forest node lies in its
closed physical triangle. -/
theorem refinementEdge_subset_nodeCell
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node : PlaneNVBNode r) :
    segment ℝ ((a.nodeTriangle node).triangle.points 0)
        ((a.nodeTriangle node).triangle.points 2) ⊆
      (a.nodeTriangle node).triangle.closedInterior := by
  let t := a.nodeTriangle node
  have hconv : Convex ℝ t.triangle.closedInterior := by
    rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  exact hconv.segment_subset
    (t.triangle.point_mem_closedInterior 0)
    (t.triangle.point_mem_closedInterior 2)

/-- The current leaves incident to the entire marked physical refinement
edge form a finite set. -/
theorem finite_refinementEdge_incidentLeaves
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r) :
    {other : PlaneNVBNode r |
      other ∈ M.leafNodes ∧
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle other).triangle.closedInterior}.Finite := by
  exact (List.finite_toSet M.leafNodes).subset (by
    intro other hother
    exact hother.1)

/-- A marked current leaf belongs to its own physical edge star. -/
theorem self_mem_refinementEdge_incidentLeaves
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) :
    node ∈ {other : PlaneNVBNode r |
      other ∈ M.leafNodes ∧
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle other).triangle.closedInterior} := by
  exact ⟨hnode, refinementEdge_subset_nodeCell a node⟩

/-- The same-generation part of the current physical edge star is finite;
the fixed uniform patch theorem must identify this set geometrically. -/
theorem finite_sameGeneration_refinementEdge_incidentLeaves
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r) :
    {other : PlaneNVBNode r |
      other ∈ M.leafNodes ∧ other.path.length = node.path.length ∧
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle other).triangle.closedInterior}.Finite := by
  exact (finite_refinementEdge_incidentLeaves M node).subset (by
    intro other hother
    exact ⟨hother.1, hother.2.2⟩)

/-- The marked current leaf is in the same-generation part of its edge
star. -/
theorem self_mem_sameGeneration_refinementEdge_incidentLeaves
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) :
    node ∈ {other : PlaneNVBNode r |
      other ∈ M.leafNodes ∧ other.path.length = node.path.length ∧
        segment ℝ ((a.nodeTriangle node).triangle.points 0)
            ((a.nodeTriangle node).triangle.points 2) ⊆
          (a.nodeTriangle other).triangle.closedInterior} := by
  exact ⟨hnode, rfl, refinementEdge_subset_nodeCell a node⟩

/-- For any distinct incident leaf in a physically conforming V2 mesh,
the entire marked edge lies in the exact common physical face. -/
theorem refinementEdge_subset_commonFace_of_incident
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node other : PlaneNVBNode r)
    (hnode : node ∈ M.leafNodes) (hother : other ∈ M.leafNodes)
    (hne : node ≠ other)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    segment ℝ ((a.nodeTriangle node).triangle.points 0)
        ((a.nodeTriangle node).triangle.points 2) ⊆
      convexHull ℝ
        (Set.range (a.nodeTriangle node).triangle.points ∩
          Set.range (a.nodeTriangle other).triangle.points) := by
  have hface := (hM node hnode other hother hne).2
  intro x hx
  rw [← hface]
  exact ⟨refinementEdge_subset_nodeCell a node hx, hincident hx⟩

/-- Every current leaf incident to the whole refinement edge contains the
bisection midpoint. This is the first geometric input to the source's
necessity argument for an unmatched coarser neighbor. -/
theorem midpoint_mem_incidentCell
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (node other : PlaneNVBNode r)
    (hincident :
      segment ℝ ((a.nodeTriangle node).triangle.points 0)
          ((a.nodeTriangle node).triangle.points 2) ⊆
        (a.nodeTriangle other).triangle.closedInterior) :
    (a.nodeTriangle node).edgeMidpoint ∈
      (a.nodeTriangle other).triangle.closedInterior := by
  apply hincident
  rw [(a.nodeTriangle node).edgeMidpoint_eq_midpoint]
  exact midpoint_mem_segment _ _

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
