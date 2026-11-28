module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetInteriorInternal

/-! A finite physical triangulation has a neighborhood of each point
meeting only triangles incident to it. This supplies the local geometric
step in applying a boundary chart to a vertex star. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem exists_incident_neighborhood_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : NVBPlane) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Metric.ball z ε, ∀ i : Fin M.val.leafNodes.length,
      x ∈ (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior →
        z ∈ (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior := by
  classical
  let K := fun i : Fin M.val.leafNodes.length =>
    (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
  have near (i : Fin M.val.leafNodes.length) : ∀ᶠ x in nhds z, x ∈ K i → z ∈ K i := by
    by_cases incident : z ∈ K i
    · exact Filter.Eventually.of_forall (fun _ _ => incident)
    · have outside := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.isClosed_closedInterior.isOpen_compl.mem_nhds incident
      filter_upwards [outside] with x hx inside
      exact (hx inside).elim
  have all : ∀ᶠ x in nhds z, ∀ i, x ∈ K i → z ∈ K i := Filter.eventually_all.mpr near
  obtain ⟨ε, positive, ball⟩ := Metric.mem_nhds_iff.mp all
  exact ⟨ε, positive, fun x hx i inside => ball hx i inside⟩

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
