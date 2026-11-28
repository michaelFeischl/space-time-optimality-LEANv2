module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceSumInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetResidualEfficiencyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal

/-! Finite spatial summation on the actual planar directed facet set. -/

public section

open Set Filter MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem union_bound {η : Measure NVBPlane} {f : NVBPlane→ℝ}
    (hf : Integrable f η) (h0 : 0≤ᵐ[η] f) (T V : Set NVBPlane) (ht : MeasurableSet T) (hv : MeasurableSet V) :
    (∫ x in T∪V,f x ∂η)≤(∫ x in T,f x ∂η)+(∫ x in V,f x ∂η) := by
  have he : T∪(V\T)=T∪V := by ext x; simp
  rw [←he,setIntegral_union disjoint_sdiff_right (hv.diff ht) hf.integrableOn hf.integrableOn]
  have hsub : (V\T)≤ᵐ[η] V := .of_forall fun _ hx => hx.1
  have hle : (∫ x in V\T,f x ∂η)≤∫ x in V,f x ∂η :=
    setIntegral_mono_set hf.integrableOn (h0.filter_mono (ae_mono Measure.restrict_le_self)) hsub
  exact add_le_add (le_refl _) hle

/-- A nonnegative integrable physical density on the domain is charged
at most six times by all oriented interior two-cell patches. -/
theorem PlaneNVBMeshV2.facetPatch_integral_sum_le_six_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (f : NVBPlane→ℝ)
    (hf : Integrable f (volume.restrict (Ω : Set NVBPlane))) (h0 : 0≤ᵐ[volume.restrict (Ω : Set NVBPlane)] f) :
    let C (n : Fin M.val.leafNodes.length) := (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
    (∑ e : M.directedFacetIndexInternal,∫ x in C e.1∪C e.2.2.val.1,f x ∂volume.restrict (Ω : Set NVBPlane)) ≤
      6*∫ x,f x ∂volume.restrict (Ω : Set NVBPlane) := by
  intro C
  let η := volume.restrict (Ω : Set NVBPlane)
  let U n := interior (C n)
  let w n := ∫ x in C n,f x ∂η
  have hm n : MeasurableSet (C n) := (a.nodeTriangle (M.val.leafNodes.get n)).triangle.isClosed_closedInterior.measurableSet
  have hw n : 0≤w n := integral_nonneg_of_ae (h0.filter_mono (ae_mono Measure.restrict_le_self))
  have hU n : U n=ᵐ[η] C n := by
    have hc : Convex ℝ (C n) := by
      unfold C
      rw [←Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull _ _
    exact (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)).filter_mono (ae_mono Measure.restrict_le_self)
  have hd : Pairwise fun n m => Disjoint (U n) (U m) := by
    intro n m hn
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (M.cell_containers_eq_internal (C n∩C m) ⟨x,by rw [interior_inter]; exact ⟨hx,hy⟩⟩ n m inter_subset_left inter_subset_right)
  have hsum : (∑ n,w n)≤∫ x,f x ∂η := by
    have eqv n : w n = ∫ x in U n,f x ∂η := setIntegral_congr_set (hU n).symm
    simp_rw [eqv]
    rw [←integral_iUnion_fintype (s:=U) (fun _ => isOpen_interior.measurableSet) hd (fun _ => hf.integrableOn)]
    exact setIntegral_le_integral hf h0
  calc
    _ ≤ ∑ e : M.directedFacetIndexInternal,(w e.1+w e.2.2.val.1) :=
      Finset.sum_le_sum fun e _ => union_bound hf h0 _ _ (hm e.1) (hm e.2.2.val.1)
    _ ≤ 6*∑ n,w n := M.directedFacet_charge_le_six_internal w hw
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

/-- Summing the physical fixed-time facet estimate over exactly the
directed interior incidences in the spatial indicator. -/
theorem exists_shape_uniform_facetFluxJump_sumResidualEfficiency (p : {m : ℕ // 1≤m}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ K : ℝ,0<K ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (b : planeNVBConformingFESubmoduleInternal p M) (f d : SpatialL2 ⟨2,by decide⟩ Ω),
      let C (n : Fin M.val.leafNodes.length) := (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
      let R (m) := M.facetCellResidualInternal p m b f d
      let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      let U := (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω)).symm L
      let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω U
      (∑ e : M.directedFacetIndexInternal,Real.sqrt (volume.real (C e.1))*‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b‖^2) ≤
        K*((∫ x,‖DG x‖^2 ∂volume.restrict (Ω : Set NVBPlane)) + ∑ n,volume.real (C n)*‖R n‖^2) := by
  obtain ⟨B,hB,est⟩ := exists_shape_uniform_facetFluxJump_residualEfficiency p σ hσ
  refine ⟨6*B,by positivity,?_⟩
  intro Ω r a hb hshape
  specialize est a hshape
  intro M b f d C R L U DG
  let η := volume.restrict (Ω : Set NVBPlane)
  let φ (x : NVBPlane) := ‖DG x‖^2
  let g (e : M.directedFacetIndexInternal) := ∫ x in C e.1∪C e.2.2.val.1,φ x ∂η
  let w n := volume.real (C n)*‖R n‖^2
  have hw n : 0≤w n := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hφ : Integrable φ η := (Lp.memLp DG).integrable_norm_pow (by decide)
  have hp : (∑ e,g e)≤6*∫ x,φ x ∂η := M.facetPatch_integral_sum_le_six_internal φ hφ (.of_forall fun _ => sq_nonneg _)
  have hq := M.directedFacet_charge_le_six_internal w hw
  calc
    _ ≤ ∑ e : M.directedFacetIndexInternal,B*(g e+w e.1+w e.2.2.val.1) :=
      Finset.sum_le_sum fun e _ => est M e.1 e.2.1 e.2.2 b f d
    _ = B*((∑ e,g e)+∑ e : M.directedFacetIndexInternal,(w e.1+w e.2.2.val.1)) := by
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ B*(6*(∫ x,φ x ∂η)+6*∑ n,w n) := mul_le_mul_of_nonneg_left (add_le_add hp hq) hB.le
    _ = _ := by ring

theorem PlaneNVBInitialV2.facetFluxJump_sumResidualEfficiency_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {m : ℕ // 1≤m}) :
    ∃ K : ℝ,0<K ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (b : planeNVBConformingFESubmoduleInternal p M) (f d : SpatialL2 ⟨2,by decide⟩ Ω),
      let C (n : Fin M.val.leafNodes.length) := (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
      let R (m) := M.facetCellResidualInternal p m b f d
      let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      let U := (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω)).symm L
      let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω U
      (∑ e : M.directedFacetIndexInternal,Real.sqrt (volume.real (C e.1))*‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 b‖^2) ≤
        K*((∫ x,‖DG x‖^2 ∂volume.restrict (Ω : Set NVBPlane)) + ∑ n,volume.real (C n)*‖R n‖^2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_facetFluxJump_sumResidualEfficiency p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
