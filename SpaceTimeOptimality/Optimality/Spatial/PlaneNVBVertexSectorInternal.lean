module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialCellPolynomialUniquenessInternal
public import Mathlib.Topology.ClusterPt

/-! Every genuine incident planar triangle enters every punctured domain
neighborhood of its vertex through its open interior. -/

public section

open Set TopologicalSpace Metric

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem vertex_sector_neighborhood_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (i : Fin M.val.leafNodes.length)
    (z : NVBPlane) (hz : z ∈ range (a.nodeTriangle (M.val.leafNodes.get i)).triangle.points)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : NVBPlane, x ∈ (Ω : Set NVBPlane) ∧ x ∈ ball z δ ∧ x ≠ z ∧
      x ∈ interior (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior := by
  let t := (a.nodeTriangle (M.val.leafNodes.get i)).triangle
  have hi := M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ i)
  have convex : Convex ℝ t.closedInterior := by
    rw [← t.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  have regular : closure (interior t.closedInterior) = t.closedInterior :=
    (convex.closure_interior_eq_closure_of_nonempty_interior hi.1).trans t.isClosed_closedInterior.closure_eq
  have hzcl : z ∈ closure (interior t.closedInterior) := by
    rw [regular]
    obtain ⟨k, rfl⟩ := hz
    exact t.point_mem_closedInterior k
  have meets : (ball z δ ∩ interior t.closedInterior).Nonempty :=
    mem_closure_iff.mp hzcl (ball z δ) isOpen_ball (mem_ball_self hδ)
  obtain ⟨x, ⟨hxball, hxint⟩, hxne⟩ :=
    (dense_compl_singleton z).inter_open_nonempty (ball z δ ∩ interior t.closedInterior)
      (isOpen_ball.inter isOpen_interior) meets
  exact ⟨x, hi.2 hxint, hxball, fun h => hxne (mem_singleton_iff.mpr h), hxint⟩

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
