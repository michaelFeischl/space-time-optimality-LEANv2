module

public import SpaceTimeOptimality.Optimality.Spatial.FiniteClosedCoverConnectivityInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexOverlapInternal

/-! A connected punctured neighborhood of a physical vertex gives the
full-edge chain of its actual incident leaves. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem vertexStar_chain_of_connected_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : NVBPlane) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ C : Set NVBPlane, IsPreconnected C → C ⊆ (Ω : Set NVBPlane) ∩ Metric.ball z ε → z ∉ C →
      let vertex := fun i : Fin M.val.leafNodes.length => (a.nodeTriangle (M.val.leafNodes.get i)).triangle
      let star := {i : Fin M.val.leafNodes.length // z ∈ range (vertex i).points}
      (∀ i : star, (C ∩ (vertex i.val).closedInterior).Nonempty) →
      ∀ i j : star, Relation.ReflTransGen (fun (u v : star) =>
        ∃ d e : Fin 3, (v.val, e) ∈ M.facetNeighborsInternal u.val d ∧
          z ∈ range ((vertex u.val).faceOpposite d).points) i j := by
  classical
  obtain ⟨ε, hε, hnear⟩ := M.exists_incident_neighborhood_internal z
  refine ⟨ε, hε, ?_⟩
  intro C hconnected hC hz vertex star hmeet i j
  let K := fun k : star => (vertex k.val).closedInterior
  let R := fun u v : star => ∃ d e : Fin 3,
    (v.val, e) ∈ M.facetNeighborsInternal u.val d ∧ z ∈ range ((vertex u.val).faceOpposite d).points
  have covered : C ⊆ ⋃ k : star, K k := by
    intro x hx
    have hcl : x ∈ closure (Ω : Set NVBPlane) := subset_closure (hC hx).1
    rw [← M.val.leafNodes_closed_cells_cover] at hcl
    obtain ⟨node, hnode, hcell⟩ := (by simpa only [mem_iUnion, exists_prop] using hcl :
      ∃ node ∈ M.val.leafNodes, x ∈ (a.nodeTriangle node).triangle.closedInterior)
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hnode
    have hzl := hnear x (hC hx).2 l hcell
    have hver := M.val.leaf_vertex_in_other_cell_is_other_vertex M.property
      (M.val.leafNodes.get i.val) (M.val.leafNodes.get l) (List.get_mem ..) (List.get_mem ..) z i.property hzl
    exact mem_iUnion.mpr ⟨⟨l, hver⟩, hcell⟩
  have edge (u v : star) (overlap : (C ∩ (K u ∩ K v)).Nonempty) :
      Relation.ReflTransGen R u v := by
    by_cases heq : u = v
    · exact heq ▸ Relation.ReflTransGen.refl
    · obtain ⟨x, hxC, hxu, hxv⟩ := overlap
      have hne : u.val ≠ v.val := fun h => heq (Subtype.ext h)
      have hxz : x ≠ z := fun h => hz (h ▸ hxC)
      exact Relation.ReflTransGen.single
        (M.vertex_overlap_edge_internal u.val v.val hne z x u.property v.property hxu hxv hxz)
  have chain := finiteClosedCover_chain_internal hconnected K
    (fun k => (vertex k.val).isClosed_closedInterior) covered (Relation.ReflTransGen R) edge i j (hmeet i) (hmeet j)
  simpa only [Relation.reflTransGen_eq_self] using chain

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
