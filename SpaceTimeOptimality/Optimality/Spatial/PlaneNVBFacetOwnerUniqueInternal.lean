module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfPlaneInternal

/-! A full leaf edge of a planar conforming triangulation has at most
one other owner. The proof uses the two real half-planes at that edge. -/

public section

open Set Affine Classical

namespace SpaceTimeOptimality.Optimality

/-- Across the common physical facet, the two barycentric coordinates
are proportional as affine functions on the whole plane. -/
theorem TwoDimNVBTriangle.facet_coord_proportional_internal (t u : TwoDimNVBTriangle) (i j : Fin 3)
    (hF : range (t.triangle.faceOpposite i).points=range (u.triangle.faceOpposite j).points) (x : NVBPlane) :
    u.facetBasisInternal.coord j x=
      u.facetBasisInternal.coord j (t.triangle.points i)*t.facetBasisInternal.coord i x := by
  let c := u.facetBasisInternal.coord j (t.triangle.points i)
  have he : u.facetBasisInternal.coord j=c • t.facetBasisInternal.coord i := by
    apply AffineMap.ext_on (t.triangle.affineSpan_eq_top (by simp [NVBPlane]))
    rintro z ⟨k,rfl⟩
    change _=c*t.facetBasisInternal.coord i (t.facetBasisInternal k)
    rw [t.facetBasisInternal.coord_apply]
    by_cases hk : i=k
    · subst k
      simp [c]
    · have hmem : t.triangle.points k∈range (t.triangle.faceOpposite i).points := by
        rw [Simplex.range_faceOpposite_points]
        exact ⟨k,Ne.symm hk,rfl⟩
      rw [hF] at hmem
      obtain ⟨l,hl⟩ := hmem
      have hz := u.facetBasis_coord_face_internal j _ ((u.triangle.faceOpposite j).point_mem_closedInterior l)
      rw [hl] at hz
      rw [ite_eq_right hk,mul_zero]
      exact hz
  exact congrArg (fun f : NVBPlane→ᵃ[ℝ]ℝ => f x) he

namespace PlaneNVBMeshV2

/-- There is at most one opposite owner of each actual leaf edge,
including uniqueness of its index among the opposite owner's faces. -/
theorem facetNeighbors_card_le_one_internal {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a) (n : Fin M.val.leafNodes.length) (i : Fin 3) :
    (M.facetNeighborsInternal n i).card≤1 := by
  apply Finset.card_le_one.mpr
  intro k hk l hl
  let t := a.nodeTriangle (M.val.leafNodes.get n)
  let u := a.nodeTriangle (M.val.leafNodes.get k.1)
  let v := a.nodeTriangle (M.val.leafNodes.get l.1)
  have h₁ := (M.facetNeighbors_mem_internal n i k).mp hk
  have h₂ := (M.facetNeighbors_mem_internal n i l).mp hl
  have h₃ := M.facetNeighbors_intersection_internal n i k hk
  have h₄ := M.facetNeighbors_intersection_internal n i l hl
  have hkl : k.1=l.1 := by
    by_contra h
    have hpair : l∈M.facetNeighborsInternal k.1 k.2 := (M.facetNeighbors_mem_internal ..).mpr
      ⟨fun e => h (M.val.leafNodes_nodup.get_inj_iff.mp e),h₁.2.symm.trans h₂.2⟩
    have huv := M.facetNeighbors_intersection_internal k.1 k.2 l hpair
    have hneg := u.facet_opposite_vertex_negative_internal v k.2 l.2 (h₁.2.symm.trans h₂.2) huv.1
    have hvt := t.facet_opposite_vertex_negative_internal v i l.2 h₂.2 h₄.1
    have htu : t.facetBasisInternal.coord i (u.triangle.points k.2)<0 := by
      apply u.facet_opposite_vertex_negative_internal t k.2 i h₁.2.symm
      exact (inter_comm ..).trans (h₃.1.trans h₃.2)
    have hp := t.facet_coord_proportional_internal v i l.2 h₂.2 (u.triangle.points k.2)
    exact hneg.not_ge (hp ▸ (mul_pos_of_neg_of_neg hvt htu).le)
  have he := h₁.2.symm.trans h₂.2
  rw [← hkl] at he
  have hfaces : (u.triangle.faceOpposite k.2).closedInterior=(u.triangle.faceOpposite l.2).closedInterior := by
    rw [← Simplex.convexHull_eq_closedInterior,← Simplex.convexHull_eq_closedInterior,he]
  apply Prod.ext hkl
  by_contra h
  have hx : u.triangle.points l.2∈(u.triangle.faceOpposite k.2).closedInterior :=
    u.triangle.point_mem_closedInterior_faceOpposite_iff.mpr (Ne.symm h)
  rw [hfaces] at hx
  exact (u.triangle.point_mem_closedInterior_faceOpposite_iff.mp hx) rfl

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
