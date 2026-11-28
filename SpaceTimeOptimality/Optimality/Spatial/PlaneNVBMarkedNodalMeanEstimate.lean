module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedNodalBound
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellMeanPoincare
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellEdgeMeanComparison
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedCellBoundary
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBBoundaryVertexFacet
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexStarMeanComparison
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexPatchSum

/-! Degree- and shape-uniform control of the nodal coefficients relative
to each physical leaf mean. -/

public section

open Set TopologicalSpace MeasureTheory Metric

namespace SpaceTimeOptimality.Optimality

private theorem two_differences (u v w : ℝ) : (u-v)^2 ≤ 2*((u-w)^2+(w-v)^2) := by
  nlinarith only [sq_nonneg ((u-w)-(w-v))]

private theorem nodal_mean_difference (p : ℕ) {N : ℝ} (hN : 0≤N)
    (bound : ∀ (B : TwoDimNVBTriangle) (z : NVBPlane), z ∈ B.triangle.closedInterior →
      ∀ f : Lp ℝ 2 (volume.restrict B.triangle.closedInterior),
        volume.real B.triangle.closedInterior * (B.projectedNodalValue p z f)^2 ≤ N*‖f‖^2)
    (B : TwoDimNVBTriangle) {σ : ℝ} (shape : diam B.triangle.closedInterior^2 ≤ σ*volume.real B.triangle.closedInterior)
    (f : NVBPlane → ℝ) (cf : ContDiff ℝ 1 f) (u : Lp ℝ 2 (volume.restrict B.triangle.closedInterior))
    (hu : ⇑u =ᵐ[volume.restrict B.triangle.closedInterior] f)
    (z : NVBPlane) (hz : z∈B.triangle.closedInterior) :
    (B.projectedNodalValue p z u-(⨍ x in B.triangle.closedInterior,f x))^2 ≤
      4*N*σ*∫ x in B.triangle.closedInterior,‖fderiv ℝ f x‖^2 := by
  let K := B.triangle.closedInterior
  let V := volume.real K
  let m := ⨍ x in K,f x
  let c : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p := ⟨MvPolynomial.C m,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩
  let v := B.searchPolynomialMapInternal p c
  let E := ∫ x in K,‖fderiv ℝ f x‖^2
  have pos : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have norm : ‖u-v‖^2 = ∫ x in K,(f x-m)^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v,hu,B.searchPolynomialMap_ae_internal p c] with x h h₁ h₂
    change v x=MvPolynomial.eval _ (MvPolynomial.C m) at h₂
    simp only [MvPolynomial.eval_C] at h₂
    have eq : (u-v) x=f x-m := h.trans (congrArg₂ (·-·) h₁ h₂)
    rw [eq,Real.inner_apply,sq]
  have bc : B.projectedNodalValue p z v=m := by simpa [v,c] using B.projectedNodalValue_polynomial p z c
  have h := bound B z hz (u-v)
  rw [map_sub,bc,norm] at h
  have pe := B.smooth_mean_poincare f cf
  have ar := B.area_pos_internal
  apply le_of_mul_le_mul_left _ ar
  apply h.trans
  apply (mul_le_mul_of_nonneg_left pe hN).trans
  calc N*(4 * diam K^2 * E) = (4*N*E)*diam K^2 := by ring
       _ ≤ (4*N*E)*(σ*V) := mul_le_mul_of_nonneg_left shape (by positivity)
       _ = _ := by ring

/-- Relative to a cell's mean, every marked interpolation coefficient on
that cell is bounded by its three vertex-patch energies. -/
theorem exists_uniform_marked_nodal_mean_bound (p : ℕ) (σ : ℝ) (hs : 0<σ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (shape : ∀ i : Fin M.val.leafNodes.length, let K := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
        diam K^2 ≤ σ*volume.real K)
      (marks : Finset (PlaneNVBNode r)) (f : TestFunction Ω ℝ ⊤) (u : SpatialL2 ⟨2,by decide⟩ Ω)
      (hu : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u) x) =ᵐ[volume.restrict (Ω : Set NVBPlane)] f)
      (i : Fin M.val.leafNodes.length) (z : NVBPlane),
      let B := fun k : Fin M.val.leafNodes.length => a.nodeTriangle (M.val.leafNodes.get k)
      let K := fun k => (B k).triangle.closedInterior
      let g := fun k => ∫ x in K k,‖fderiv ℝ (f : NVBPlane → ℝ) x‖^2
      z∈K i → (M.markedNodalValue marks p z u - (⨍ x in K i,f x))^2 ≤ D * M.vertexPatchSum g i := by
  classical
  obtain ⟨N,hN,bound⟩ := exists_uniform_projectedNodalValue_bound p
  let H := (σ*volume.real (closedBall (0:NVBPlane) 1))^2*σ
  let D := 2*(4*N*σ+H+σ)
  have hH : 0≤H := mul_nonneg (sq_nonneg _) hs.le
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro Ω r a M shape marks f u hu i z B K g hz
  let m k := ⨍ x in K k,f x
  let P := M.vertexPatchSum g i
  have pos (k) : 0≤g k := integral_nonneg fun _ => sq_nonneg _
  have hP : 0≤P := M.vertexPatchSum_nonneg pos i
  have cf : ContDiff ℝ 1 (f : NVBPlane → ℝ) := f.contDiff.of_le (by simp)
  have star (k : Fin M.val.leafNodes.length) (j : Fin 3) (hit : (B i).triangle.points j ∈ range (B k).triangle.points) :
      (m k-m i)^2 ≤ H*P := by
    let x := (B i).triangle.points j
    have hi : x ∈ range (B i).triangle.points := mem_range_self j
    have le := M.smooth_vertex_star_mean_sq hs shape f cf x ⟨k,hit⟩ ⟨i,hi⟩
    apply le.trans
    dsimp only [H]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (M.vertexStar_sum_le_patch pos i j) hs.le) (sq_nonneg _)
  have edge (k : Fin M.val.leafNodes.length) (d : Fin 3) (outer : ¬(M.facetNeighborsInternal k d).Nonempty) :
      (m k)^2 ≤ σ*g k := by
    let F := ((B k).triangle.faceOpposite d).closedInterior
    have zero : (⨍ x in F,f x ∂μH[1])=0 := by
      rw [setAverage_eq]
      have off : (∫ x in F,f x ∂μH[1])=0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        (f.zero_on_compl (Ω.isOpen.frontier_eq ▸ (M.facet_subset_frontier_of_no_neighbor k d outer hx)).2)
      simp [off]
    have raw : 4*volume.real (K k)*((⨍ x in F,f x ∂μH[1])-m k)^2 ≤ diam (K k)^2*g k :=
      (B k).smooth_cell_edge_mean_sq d f cf
    rw [zero,zero_sub,neg_sq] at raw
    have V := (B k).area_pos_internal
    apply le_of_mul_le_mul_left _ V
    have upper := (mul_le_mul_of_nonneg_right (shape k) (pos k))
    apply (show volume.real (K k)*(m k)^2 ≤ 4*volume.real (K k)*(m k)^2 by
      nlinarith only [mul_nonneg V.le (sq_nonneg (m k))]).trans
    exact raw.trans (upper.trans_eq (by ring))
  have common (k : Fin M.val.leafNodes.length) (hk : z∈K k) :
      ∃ j : Fin 3,(B i).triangle.points j ∈ range (B k).triangle.points := by
    by_cases eq : M.val.leafNodes.get i=M.val.leafNodes.get k
    · have same : B i=B k := congrArg a.nodeTriangle eq
      exact ⟨0,by rw [same]; exact mem_range_self _⟩
    · have e := (M.property _ (List.get_mem _ i) _ (List.get_mem _ k) eq).2
      have both : z ∈ convexHull ℝ (range (B i).triangle.points ∩ range (B k).triangle.points) := e ▸ ⟨hz,hk⟩
      by_contra! bad
      have emp : range (B i).triangle.points ∩ range (B k).triangle.points=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨⟨v,rfl⟩,h⟩
        exact bad v h
      simp [emp] at both
  by_cases boundary : z ∈ frontier (Ω : Set NVBPlane)
  · rw [M.markedNodalValue_boundary marks p z boundary]
    change (0-m i)^2 ≤ D*P
    by_cases vertex : z ∈ range (B i).triangle.points
    · obtain ⟨k,d,inc,outer⟩ := M.exists_unmatched_facet_at_boundary_vertex z i vertex boundary
      have vk : z∈range (B k).triangle.points := by
        change z ∈ range ((B k).triangle.faceOpposite d).points at inc
        rw [(B k).triangle.range_faceOpposite_points d] at inc
        exact image_subset_range _ _ inc
      obtain ⟨j,hj⟩ := vertex
      have hit : (B i).triangle.points j∈range (B k).triangle.points := hj.symm ▸ vk
      have size := M.le_vertexPatchSum_of_incident pos i k j hit
      have h₁ := (edge k d outer).trans (mul_le_mul_of_nonneg_left size hs.le)
      have h₂ := star k j hit
      have HN := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hN.le) hs.le) hP
      dsimp only [D]
      nlinarith only [h₁,h₂,two_differences 0 (m i) (m k),HN]
    · obtain ⟨d,_,outer⟩ := M.exists_open_unmatched_facet_of_not_vertex i z hz boundary vertex
      have size := M.le_vertexPatchSum_of_incident pos i i 0 (mem_range_self 0)
      have h₁ := (edge i d outer).trans (mul_le_mul_of_nonneg_left size hs.le)
      have le : σ ≤ D := by dsimp [D]; linarith [mul_pos (mul_pos (by norm_num : (0:ℝ)<4) hN) hs]
      simpa using h₁.trans (mul_le_mul_of_nonneg_right le hP)
  · obtain ⟨k,hk,eq⟩ := M.exists_markedNodalValue_owner marks p z boundary (M.val.leafNodes.get i) (List.get_mem _ i) hz
    obtain ⟨j,hit⟩ := common k hk
    have size := M.le_vertexPatchSum_of_incident pos i k j hit
    let U := M.cellL2RestrictionInternal _ (List.get_mem _ k) u
    have ae : ⇑U =ᵐ[volume.restrict (K k)] f := (M.cellL2Restriction_ae_internal _ (List.get_mem _ k) u).trans
      (hu.filter_mono (ae_mono (M.leaf_volume_restrict_le_domain_internal _ (List.get_mem _ k))))
    have le := nodal_mean_difference p hN.le bound (B k) (shape k) f cf U ae z hk
    rw [eq]
    let nodal := (B k).projectedNodalValue p z U
    change (nodal-m i)^2 ≤ D*P
    have h₁ := le.trans (mul_le_mul_of_nonneg_left size (by positivity))
    have h₂ := star k j hit
    have extra := mul_nonneg hs.le hP
    dsimp only [D]
    nlinarith only [h₁,h₂,two_differences nodal (m i) (m k),extra]

end SpaceTimeOptimality.Optimality
