module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexNeighborhoodInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetImmediateNecessityV2Internal

/-! Distinct conforming triangles incident to a vertex can meet away from
that vertex only along a full edge containing it. -/

public section

open Set Affine

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem vertex_overlap_edge_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a) (i j : Fin M.val.leafNodes.length) (hne : i ≠ j)
    (z x : NVBPlane)
    (hzi : z ∈ range (a.nodeTriangle (M.val.leafNodes.get i)).triangle.points)
    (hzj : z ∈ range (a.nodeTriangle (M.val.leafNodes.get j)).triangle.points)
    (hxi : x ∈ (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior)
    (hxj : x ∈ (a.nodeTriangle (M.val.leafNodes.get j)).triangle.closedInterior)
    (hxz : x ≠ z) :
    ∃ d e : Fin 3, (j, e) ∈ M.facetNeighborsInternal i d ∧
      z ∈ range (((a.nodeTriangle (M.val.leafNodes.get i)).triangle.faceOpposite d).points) := by
  classical
  let t := (a.nodeTriangle (M.val.leafNodes.get i)).triangle
  let u := (a.nodeTriangle (M.val.leafNodes.get j)).triangle
  let E := range t.points ∩ range u.points
  have hnodes : M.val.leafNodes.get i ≠ M.val.leafNodes.get j :=
    fun h => hne (M.val.leafNodes_nodup.get_inj_iff.mp h)
  obtain ⟨hdiff, hinter⟩ := M.property _ (List.get_mem ..) _ (List.get_mem ..) hnodes
  have hproper : E ⊂ range t.points := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨inter_subset_left, ?_⟩
    intro he
    have hsub : range t.points ⊆ range u.points := he ▸ inter_subset_right
    have hr := t.independent.injective.range_eq_range_iff_subset.mpr hsub
    exact hdiff (by rw [← Simplex.convexHull_eq_closedInterior,
      ← Simplex.convexHull_eq_closedInterior, hr])
  have hlt := ncard_lt_ncard hproper
  have hthree : (range t.points).ncard = 3 := by
    rw [ncard_range_of_injective t.independent.injective]; norm_num
  have hz : z ∈ E := ⟨hzi, hzj⟩
  have hfinite : E.Finite := (finite_range t.points).inter_of_left _
  have hpos : 0 < E.ncard := (ncard_pos hfinite).mpr ⟨z, hz⟩
  have htwo : E.ncard = 2 := by
    by_contra hbad
    have hone : E.ncard = 1 := by omega
    obtain ⟨y, hy⟩ := ncard_eq_one.mp hone
    have hzy : z = y := by simpa only [hy, mem_singleton_iff] using hz
    have hx : x ∈ convexHull ℝ E := hinter ▸ (show x ∈ t.closedInterior ∩ u.closedInterior from ⟨hxi, hxj⟩)
    rw [hy, convexHull_singleton, mem_singleton_iff] at hx
    exact hxz (hx.trans hzy.symm)
  have face (s : Triangle ℝ NVBPlane) (hsub : E ⊆ range s.points) :
      ∃ d : Fin 3, E = range (s.faceOpposite d).points := by
    have missing : ∃ d, s.points d ∉ E := by
      by_contra! hall
      have heq : E = range s.points := Subset.antisymm hsub (by rintro _ ⟨d, rfl⟩; exact hall d)
      have hcard : (range s.points).ncard = 3 := by
        rw [ncard_range_of_injective s.independent.injective]; norm_num
      rw [heq, hcard] at htwo
      omega
    obtain ⟨d, hd⟩ := missing
    refine ⟨d, eq_of_subset_of_ncard_le ?_ ?_⟩
    · rw [Simplex.range_faceOpposite_points]
      intro y hy
      obtain ⟨e, he⟩ := hsub hy
      refine ⟨e, ?_, he⟩
      change e ≠ d
      intro h
      subst e
      exact hd (he.symm ▸ hy)
    · rw [ncard_range_of_injective (s.faceOpposite d).independent.injective, htwo]
      norm_num
  obtain ⟨d, hd⟩ := face t inter_subset_left
  obtain ⟨e, he⟩ := face u inter_subset_right
  exact ⟨d, e, (M.facetNeighbors_mem_internal i d (j, e)).mpr ⟨hnodes, hd.symm.trans he⟩, hd ▸ hz⟩

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
