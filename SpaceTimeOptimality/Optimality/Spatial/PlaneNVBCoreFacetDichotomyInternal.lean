module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetParentInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceInternal

/-! An actual fine interior edge is either within one coarse physical cell
or lies in the full common coarse edge of two distinct parent cells. -/

@[expose] public section

open Set Affine

namespace SpaceTimeOptimality.Optimality

private theorem two_vertices_are_face_internal (t : TwoDimNVBTriangle)
    (E : Set NVBPlane) (hsub : E ⊆ range t.triangle.points)
    (hcard : E.ncard = 2) :
    ∃ i : Fin 3, E = range (t.triangle.faceOpposite i).points := by
  have face0 : range (t.triangle.faceOpposite 0).points =
      {t.triangle.points 1,t.triangle.points 2} := by
    rw [Simplex.range_faceOpposite_points]
    have hidx : ({(0:Fin 3)}ᶜ : Set (Fin 3)) = {1,2} := by
      ext z; fin_cases z <;> simp
    rw [hidx]
    simp
  have face1 : range (t.triangle.faceOpposite 1).points =
      {t.triangle.points 0,t.triangle.points 2} := by
    rw [Simplex.range_faceOpposite_points]
    have hidx : ({(1:Fin 3)}ᶜ : Set (Fin 3)) = {0,2} := by
      ext z; fin_cases z <;> simp
    rw [hidx]
    simp
  have face2 : range (t.triangle.faceOpposite 2).points =
      {t.triangle.points 0,t.triangle.points 1} := by
    rw [Simplex.range_faceOpposite_points]
    have hidx : ({(2:Fin 3)}ᶜ : Set (Fin 3)) = {0,1} := by
      ext z; fin_cases z <;> simp
    rw [hidx]
    simp
  have hcases : E = {t.triangle.points 0,t.triangle.points 1} ∨
      E = {t.triangle.points 0,t.triangle.points 2} ∨
      E = {t.triangle.points 1,t.triangle.points 2} := by
    obtain ⟨x,y,hxy,hE⟩ := Set.ncard_eq_two.mp hcard
    rw [hE] at hsub ⊢
    obtain ⟨i,hi⟩ := hsub (by simp : x ∈ ({x,y} : Set NVBPlane))
    obtain ⟨j,hj⟩ := hsub (by simp : y ∈ ({x,y} : Set NVBPlane))
    subst x
    subst y
    fin_cases i <;> fin_cases j <;> simp_all [Set.pair_comm]
    all_goals exact Or.inl (Set.pair_comm _ _)
  rcases hcases with h | h | h
  · exact ⟨2,h.trans face2.symm⟩
  · exact ⟨1,h.trans face1.symm⟩
  · exact ⟨0,h.trans face0.symm⟩

/-- Adjacent actual fine cells either have the same unique coarse parent,
or their whole fine common edge lies on an actual common coarse facet. -/
theorem PlaneNVBMeshV2.fineFacet_sameParent_or_coarseFacet_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (n : Fin N.val.leafNodes.length) (i : Fin 3)
    (k : N.facetNeighborsInternal n i) :
    let m := M.fineCell_coarseParentInternal N history n
    let q := M.fineCell_coarseParentInternal N history k.val.1
    m = q ∨ m ≠ q ∧ ∃ d e : Fin 3,
      (q,e) ∈ M.facetNeighborsInternal m d ∧
      ((a.nodeTriangle (N.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior ⊆
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior ∧
      ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior =
        ((a.nodeTriangle (M.val.leafNodes.get q)).triangle.faceOpposite e).closedInterior := by
  intro m q
  by_cases hmq : m=q
  · exact Or.inl hmq
  right
  let t := a.nodeTriangle (M.val.leafNodes.get m)
  let u := a.nodeTriangle (M.val.leafNodes.get q)
  let f := a.nodeTriangle (N.val.leafNodes.get n)
  let g := a.nodeTriangle (N.val.leafNodes.get k.val.1)
  let F := (f.triangle.faceOpposite i).closedInterior
  let E := range t.triangle.points ∩ range u.triangle.points
  have hp : f.triangle.closedInterior ⊆ t.triangle.closedInterior :=
    M.fineCell_coarseParent_contains_internal N history n
  have hq : g.triangle.closedInterior ⊆ u.triangle.closedInterior :=
    M.fineCell_coarseParent_contains_internal N history k.val.1
  have hfine := (N.facetNeighbors_intersection_internal n i k.val k.property).1
  have hF : F ⊆ t.triangle.closedInterior ∩ u.triangle.closedInterior := by
    intro x hx
    have hmem : x∈f.triangle.closedInterior∩g.triangle.closedInterior := hfine.symm ▸ hx
    exact ⟨hp hmem.1,hq hmem.2⟩
  have hnodes : M.val.leafNodes.get m ≠ M.val.leafNodes.get q := by
    intro he
    exact hmq (M.val.leafNodes_nodup.get_inj_iff.mp he)
  obtain ⟨hdistinct,hcoarse⟩ := M.property _ (List.get_mem _ m) _ (List.get_mem _ q) hnodes
  have hEsubt : E ⊆ range t.triangle.points := inter_subset_left
  have hEsubu : E ⊆ range u.triangle.points := inter_subset_right
  have hlt : E.ncard < 3 := by
    have hproper : E ⊂ range t.triangle.points := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨hEsubt,?_⟩
      intro heq
      have htu : range t.triangle.points ⊆ range u.triangle.points := by
        rw [← heq]
        exact hEsubu
      have hr := t.triangle.independent.injective.range_eq_range_iff_subset.mpr htu
      exact hdistinct (by rw [← Simplex.convexHull_eq_closedInterior,
        ← Simplex.convexHull_eq_closedInterior,hr])
    have hcard : (range t.triangle.points).ncard = 3 := by
      rw [ncard_range_of_injective t.triangle.independent.injective]
      norm_num
    simpa only [hcard] using ncard_lt_ncard hproper
  have hcard : E.ncard = 2 := by
    interval_cases hnum : E.ncard
    · have hE : E = ∅ := (Set.ncard_eq_zero (by toFinite_tac)).mp hnum
      have hx : (f.triangle.faceOpposite i).points 0∈F :=
        (f.triangle.faceOpposite i).point_mem_closedInterior 0
      have hxE : (f.triangle.faceOpposite i).points 0∈convexHull ℝ E := hcoarse ▸ hF hx
      simpa [hE] using hxE
    · obtain ⟨v,hE⟩ := Set.ncard_eq_one.mp hnum
      have hx (j : Fin 2) : (f.triangle.faceOpposite i).points j=v := by
        have hz : (f.triangle.faceOpposite i).points j∈F :=
          (f.triangle.faceOpposite i).point_mem_closedInterior j
        have hzE : (f.triangle.faceOpposite i).points j∈convexHull ℝ E := hcoarse ▸ hF hz
        simpa [hE] using hzE
      exact False.elim ((f.triangle.faceOpposite i).independent.injective
        (hx 0 |>.trans (hx 1).symm) |> (by decide : (0:Fin 2)≠1))
    · rfl
  obtain ⟨d,hd⟩ := two_vertices_are_face_internal t E hEsubt hcard
  obtain ⟨e,he⟩ := two_vertices_are_face_internal u E hEsubu hcard
  have hfacet : (q,e) ∈ M.facetNeighborsInternal m d :=
    (M.facetNeighbors_mem_internal m d (q,e)).mpr ⟨hnodes,hd.symm.trans he⟩
  refine ⟨hmq,d,e,hfacet,?_,?_⟩
  · intro x hx
    have hz : x∈convexHull ℝ E := hcoarse ▸ hF hx
    rw [hd,Simplex.convexHull_eq_closedInterior] at hz
    exact hz
  · rw [← Simplex.convexHull_eq_closedInterior,← Simplex.convexHull_eq_closedInterior]
    rw [← hd,← he]

end SpaceTimeOptimality.Optimality
