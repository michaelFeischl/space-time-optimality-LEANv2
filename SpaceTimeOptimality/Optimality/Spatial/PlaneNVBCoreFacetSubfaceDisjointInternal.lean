module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOpenEdgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetContainingCellInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceSumInternal

/-! Relative interiors of actual fine facets and their physical incidence. -/

@[expose] public section

open Set Affine MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem TwoDimNVBTriangle.facetBasis_coord_pos_openEdge_internal
    (t : TwoDimNVBTriangle) (i j : Fin 3) (hij : j ≠ i)
    {x : NVBPlane}
    (hx : x ∈ openSegment ℝ
      ((t.triangle.faceOpposite i).points 0) ((t.triangle.faceOpposite i).points 1)) :
    0 < t.facetBasisInternal.coord j x := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨s,hs,rfl⟩ := hx
  let v := (t.triangle.faceOpposite i).points
  have hr : range v = t.triangle.points '' ({i}ᶜ : Set (Fin 3)) :=
    t.triangle.range_faceOpposite_points i
  have hnn (l : Fin 2) : 0 ≤ t.facetBasisInternal.coord j (v l) := by
    obtain ⟨m,_,hm⟩ := hr ▸ (mem_range_self l : v l ∈ range v)
    rw [← hm]
    change 0 ≤ t.facetBasisInternal.coord j (t.facetBasisInternal m)
    rw [t.facetBasisInternal.coord_apply]
    split_ifs <;> norm_num
  have hj : t.triangle.points j ∈ range v := hr ▸
    (show t.triangle.points j ∈ t.triangle.points '' ({i}ᶜ : Set (Fin 3)) from ⟨j,hij,rfl⟩)
  obtain ⟨l,hl⟩ := hj
  have hon : t.facetBasisInternal.coord j (v l) = 1 := by
    rw [hl]
    exact (t.facetBasisInternal.coord_apply j j).trans (ite_eq_left rfl)
  rw [(t.facetBasisInternal.coord j).apply_lineMap,AffineMap.lineMap_apply_module]
  simp only [smul_eq_mul]
  fin_cases l
  · change t.facetBasisInternal.coord j (v 0) = 1 at hon
    rw [hon,mul_one]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr hs.2) (mul_nonneg hs.1.le (hnn 1))
  · change t.facetBasisInternal.coord j (v 1) = 1 at hon
    rw [hon,mul_one]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hnn 0)) hs.1

theorem TwoDimNVBTriangle.openFacets_disjoint_internal
    (t : TwoDimNVBTriangle) (i j : Fin 3) (hij : i ≠ j) :
    Disjoint
      (openSegment ℝ ((t.triangle.faceOpposite i).points 0) ((t.triangle.faceOpposite i).points 1))
      (openSegment ℝ ((t.triangle.faceOpposite j).points 0) ((t.triangle.faceOpposite j).points 1)) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hz : t.facetBasisInternal.coord j x = 0 :=
    t.facetBasis_coord_face_internal j x
      (by rw [t.facet_closedInterior_eq_segment_internal j]
          exact openSegment_subset_segment ℝ _ _ hxj)
  exact (t.facetBasis_coord_pos_openEdge_internal i j hij.symm hxi).ne' hz

theorem PlaneNVBMeshV2.facetNeighbors_of_openEdge_mem_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a)
    (n m : Fin M.val.leafNodes.length) (hnm : n ≠ m) (i : Fin 3)
    {z : NVBPlane}
    (hz : z ∈ openSegment ℝ
      (((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).points 0)
      (((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).points 1))
    (hzm : z ∈ (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior) :
    ∃ j : Fin 3, (m,j) ∈ M.facetNeighborsInternal n i := by
  let t := a.nodeTriangle (M.val.leafNodes.get n)
  let u := a.nodeTriangle (M.val.leafNodes.get m)
  let T := t.triangle
  let U := u.triangle
  let F := range (T.faceOpposite i).points
  let E := range T.points ∩ range U.points
  have hnodes : M.val.leafNodes.get n ≠ M.val.leafNodes.get m :=
    fun h => hnm (M.val.leafNodes_nodup.get_inj_iff.mp h)
  obtain ⟨hdiff,hinter⟩ := M.property _ (List.get_mem ..) _ (List.get_mem ..) hnodes
  have hzt : z ∈ T.closedInterior := by
    have hzF : z ∈ (T.faceOpposite i).closedInterior := by
      rw [t.facet_closedInterior_eq_segment_internal i]
      exact openSegment_subset_segment ℝ _ _ hz
    rw [← Simplex.convexHull_eq_closedInterior] at hzF ⊢
    have hsub : range (T.faceOpposite i).points ⊆ range T.points := by
      rw [Simplex.range_faceOpposite_points]
      exact image_subset_range _ _
    exact convexHull_mono hsub hzF
  have hze : z ∈ convexHull ℝ E :=
    hinter ▸ (show z ∈ T.closedInterior ∩ U.closedInterior from ⟨hzt,hzm⟩)
  have hFE : F ⊆ E := by
    change range (T.faceOpposite i).points ⊆ _
    rw [Simplex.range_faceOpposite_points]
    rintro x ⟨k,hki,rfl⟩
    change k ≠ i at hki
    by_contra hmiss
    have hsub : E ⊆ range (T.faceOpposite k).points := by
      rw [Simplex.range_faceOpposite_points]
      rintro x hx
      obtain ⟨l,hl⟩ := hx.1
      refine ⟨l,?_,hl⟩
      change l ≠ k
      rintro rfl
      exact hmiss (hl.symm ▸ hx)
    have hzz := convexHull_mono hsub hze
    rw [Simplex.convexHull_eq_closedInterior] at hzz
    have hzero := t.facetBasis_coord_face_internal k z hzz
    exact (t.facetBasis_coord_pos_openEdge_internal i k hki hz).ne' hzero
  have hex : ∃ j : Fin 3, U.points j ∉ range T.points := by
    by_contra! hall
    have hu : range U.points ⊆ range T.points := by rintro x ⟨j,rfl⟩; exact hall j
    have hr := U.independent.injective.range_eq_range_iff_subset.mpr hu
    exact hdiff (by rw [← Simplex.convexHull_eq_closedInterior,
      ← Simplex.convexHull_eq_closedInterior,hr])
  obtain ⟨j,hj⟩ := hex
  have hh : F ⊆ range (U.faceOpposite j).points := by
    rw [Simplex.range_faceOpposite_points]
    intro x hx
    obtain ⟨l,hl⟩ := (hFE hx).2
    refine ⟨l,?_,hl⟩
    change l ≠ j
    rintro rfl
    exact hj (hl.symm ▸ (hFE hx).1)
  have h₂ (s : Triangle ℝ NVBPlane) (j : Fin 3) :
      (range (s.faceOpposite j).points).ncard = 2 := by
    rw [ncard_range_of_injective (s.faceOpposite j).independent.injective]
    norm_num
  refine ⟨j,(M.facetNeighbors_mem_internal ..).mpr ⟨hnodes,?_⟩⟩
  exact eq_of_subset_of_ncard_le hh ((h₂ U j).le.trans (h₂ T i).ge)

theorem PlaneNVBMeshV2.openFacets_overlap_eq_or_neighbor_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a)
    (n m : Fin M.val.leafNodes.length) (i j : Fin 3)
    {x : NVBPlane}
    (hn : x ∈ openSegment ℝ
      (((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).points 0)
      (((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).points 1))
    (hm : x ∈ openSegment ℝ
      (((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite j).points 0)
      (((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite j).points 1)) :
    (n,i) = (m,j) ∨ (m,j) ∈ M.facetNeighborsInternal n i := by
  by_cases he : n=m
  · subst m
    have hij : i=j := by
      by_contra h
      have hdisj := (a.nodeTriangle (M.val.leafNodes.get n)).openFacets_disjoint_internal i j h
      exact (Set.disjoint_left.mp hdisj) hn hm
    exact Or.inl (Prod.ext rfl hij)
  · right
    have hclosed : x ∈ (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior := by
      let t := a.nodeTriangle (M.val.leafNodes.get m)
      have hface : x ∈ (t.triangle.faceOpposite j).closedInterior := by
        rw [t.facet_closedInterior_eq_segment_internal j]
        exact openSegment_subset_segment ℝ _ _ hm
      rw [← Simplex.convexHull_eq_closedInterior] at hface ⊢
      apply convexHull_mono ?_ hface
      rw [Simplex.range_faceOpposite_points]
      exact image_subset_range _ _
    obtain ⟨d,hd⟩ := M.facetNeighbors_of_openEdge_mem_internal n m he i hn hclosed
    have hfaces := (M.facetNeighbors_intersection_internal n i (m,d) hd).2
    have hfaceN : x ∈
        ((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior := by
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      rw [t.facet_closedInterior_eq_segment_internal i]
      exact openSegment_subset_segment ℝ _ _ hn
    have hfaceM : x ∈
        ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite d).closedInterior :=
      hfaces ▸ hfaceN
    have hdj : d=j := by
      by_contra h
      have hzero := (a.nodeTriangle (M.val.leafNodes.get m)).facetBasis_coord_face_internal d x hfaceM
      exact ((a.nodeTriangle (M.val.leafNodes.get m)).facetBasis_coord_pos_openEdge_internal j d h hm).ne' hzero
    exact hdj ▸ hd

noncomputable def PlaneNVBMeshV2.directedFacetOpenEdgeInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (N : PlaneNVBMeshV2 Ω r a) (e : N.directedFacetIndexInternal) : Set NVBPlane :=
  openSegment ℝ
    (((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).points 0)
    (((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).points 1)

theorem PlaneNVBMeshV2.directedFacet_ownerFacet_injective_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (N : PlaneNVBMeshV2 Ω r a) :
    Function.Injective (fun e : N.directedFacetIndexInternal => (e.1,e.2.1)) := by
  rintro ⟨n,i,k⟩ ⟨m,j,l⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  have hkl : k.val=l.val :=
    (Finset.card_le_one.mp (N.facetNeighbors_card_le_one_internal n i)) k.val k.property l.val l.property
  cases Subtype.ext hkl
  rfl

noncomputable def PlaneNVBMeshV2.coreBoundaryDirectedFacetIndexInternal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) : Type :=
  {e : N.directedFacetIndexInternal //
    M.fineCell_coarseParentInternal N history e.1 = m ∧
    M.fineCell_coarseParentInternal N history e.2.2.val.1 ≠ m}

theorem PlaneNVBMeshV2.coreBoundaryDirectedFacet_openEdges_disjoint_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (m : Fin M.val.leafNodes.length) :
    Pairwise fun e e' : M.coreBoundaryDirectedFacetIndexInternal N history m =>
      Disjoint (N.directedFacetOpenEdgeInternal e.val)
        (N.directedFacetOpenEdgeInternal e'.val) := by
  intro e e' hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hover := N.openFacets_overlap_eq_or_neighbor_internal
    e.val.1 e'.val.1 e.val.2.1 e'.val.2.1 hx hy
  rcases hover with heq | hneighbor
  · have he : e.val=e'.val := N.directedFacet_ownerFacet_injective_internal heq
    exact hne (Subtype.ext he)
  · have hother : e.val.2.2.val = (e'.val.1,e'.val.2.1) :=
      (Finset.card_le_one.mp (N.facetNeighbors_card_le_one_internal e.val.1 e.val.2.1))
        e.val.2.2.val e.val.2.2.property _ hneighbor
    have hm' : M.fineCell_coarseParentInternal N history e'.val.1 = m := e'.property.1
    exact e.property.2 (by rw [hother]; exact hm')

theorem TwoDimNVBTriangle.facet_closedSdiffEndpoints_eq_openEdge_internal
    (t : TwoDimNVBTriangle) (i : Fin 3) :
    (t.triangle.faceOpposite i).closedInterior \
      {((t.triangle.faceOpposite i).points 0),((t.triangle.faceOpposite i).points 1)} =
    openSegment ℝ ((t.triangle.faceOpposite i).points 0)
      ((t.triangle.faceOpposite i).points 1) := by
  let A := (t.triangle.faceOpposite i).points 0
  let B := (t.triangle.faceOpposite i).points 1
  have hne : A ≠ B := (t.triangle.faceOpposite i).independent.injective.ne (by decide)
  have ha : A ∉ openSegment ℝ A B := by
    intro h
    exact hne (left_mem_openSegment_iff.mp h)
  have hb : B ∉ openSegment ℝ A B := by
    intro h
    exact hne (right_mem_openSegment_iff.mp h)
  rw [t.facet_closedInterior_eq_segment_internal i,
    ← insert_endpoints_openSegment ℝ A B]
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx,hnot⟩
    rcases hx with hA|hB|hU
    · exact (hnot (Or.inl hA)).elim
    · exact (hnot (Or.inr hB)).elim
    · exact hU
  · intro hx
    refine ⟨Or.inr (Or.inr hx),?_⟩
    rintro (hA|hB)
    · subst x
      exact ha hx
    · subst x
      exact hb hx

end SpaceTimeOptimality.Optimality
