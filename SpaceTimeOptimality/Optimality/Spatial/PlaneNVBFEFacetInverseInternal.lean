module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPatchSummationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellLaplacianInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal

/-! Physical inverse bounds for the actual directed interior-facet jumps of
a conforming planar FE field and its time-polynomial realization. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem residualEnergyZero
    {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (v : SpatialH10 ⟨2,by decide⟩ Ω) :
    let L := planeNVBFacetDualResidualInternal Ω 0 0 v
    let U := (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω)).symm L
    let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := U.gradient ⟨2,by decide⟩ Ω
    (∫ x, ‖G x‖^2 ∂volume.restrict (Ω : Set NVBPlane))=‖v‖^2 := by
  intro L U G
  have hL : L= -(heatVariationalLaplacianInternal ⟨2,by decide⟩ Ω v) := by
    simp only [L,planeNVBFacetDualResidualInternal,sub_self,zero_sub]
  have nL : ‖L‖=‖v‖ := by
    rw [hL,norm_neg]
    exact heatVariationalLaplacian_norm_eq_internal _ _ _
  have eqv := heatDualRiesz_gradientIntegral_eq_normSq_internal ⟨2,by decide⟩ Ω L
  exact eqv.trans (congrArg (fun s : ℝ => s^2) nL)

private theorem zeroCellResidual
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (n : Fin M.val.leafNodes.length) (u : planeNVBConformingFESubmoduleInternal p M) :
    M.facetCellResidualInternal p n u 0 0 = M.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n) u := by
  unfold PlaneNVBMeshV2.facetCellResidualInternal
  rw [sub_self,zero_add]

/-- The directed flux-jump sum is bounded by the actual global Dirichlet
energy. Zero pivot values specialize the two-cell bubble estimate to the
Riesz representative of the negative variational Laplacian of the FE field. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feFacetInverse
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (u : planeNVBConformingFESubmoduleInternal p M),
      (∑ e : M.directedFacetIndexInternal,
        (a.nodeTriangle (M.val.leafNodes.get e.1)).estimatorSizeInternal *
          ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u‖^2) ≤ C*‖u.val‖^2 := by
  let eff := exists_shape_uniform_facetFluxJump_sumResidualEfficiency p σ hσ
  let K := eff.choose
  have hK : 0<K := eff.choose_spec.1
  let inv := exists_shape_uniform_feCellLaplacianInverse p σ hσ
  let D := inv.choose
  have hD : 0<D := inv.choose_spec.1
  refine ⟨K*(1+D),mul_pos hK (add_pos zero_lt_one hD),?_⟩
  intro Ω r a bounded shape M u
  let L := planeNVBFacetDualResidualInternal Ω 0 0 u.val
  let U := (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω)).symm L
  let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := U.gradient ⟨2,by decide⟩ Ω
  let A (n : Fin M.val.leafNodes.length) :=
    volume.real (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
  let R (n : Fin M.val.leafNodes.length) := M.facetCellResidualInternal p n u 0 0
  have gradientEnergy : (∫ x, ‖G x‖^2 ∂volume.restrict (Ω : Set NVBPlane))=‖u.val‖^2 :=
    residualEnergyZero u.val
  have laplacianEnergy : (∑ n,A n*‖R n‖^2)≤D*‖u.val‖^2 := by
    change (∑ n,A n*‖M.facetCellResidualInternal p n u 0 0‖^2)≤_
    simp_rw [zeroCellResidual]
    exact (inv.choose_spec.2 a shape M u).2
  calc
    _ ≤ K*((∫ x, ‖G x‖^2 ∂volume.restrict (Ω : Set NVBPlane)) + ∑ n,A n*‖R n‖^2) :=
      eff.choose_spec.2 a shape M u 0 0
    _ ≤ K*(‖u.val‖^2 + D*‖u.val‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add gradientEnergy.le laplacianEnergy) hK.le
    _ = _ := by rw [mul_assoc,add_mul,one_mul]

/-- The directed flux-jump sum is bounded by the actual global Dirichlet
energy. Zero pivot values specialize the two-cell bubble estimate to the
Riesz representative of the negative variational Laplacian of the FE field. -/
theorem PlaneNVBInitialV2.feFacetInverse_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (u : planeNVBConformingFESubmoduleInternal p M),
      (∑ e : M.directedFacetIndexInternal,
        (a.nodeTriangle (M.val.leafNodes.get e.1)).estimatorSizeInternal *
          ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u‖^2) ≤ C*‖u.val‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feFacetInverse p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

private theorem normEnergy {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : Lp E 2 μ) (v : X→E)
    (hw : ⇑w=ᵐ[μ] v) : ‖w‖^2 = ∫ t, ‖v t‖^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq w,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw] with t ht
  exact (real_inner_self_eq_norm_sq (w t)).trans (congrArg (fun e : E => ‖e‖^2) ht)

/-- Integration of the directed jump inverse on the physical time slab.
The positive constant is fixed before the mesh, slab and FE polynomial. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feFacetInverse_time
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount)
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M)),
      let S := planeNVBConformingFESubmoduleInternal p M
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      (∑ e : M.directedFacetIndexInternal,
        (a.nodeTriangle (M.val.leafNodes.get e.1)).estimatorSizeInternal *
          ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2) ≤
        C*‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B)‖^2 := by
  obtain ⟨C,hC,inverse⟩ := exists_shape_uniform_feFacetInverse p σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T I i M B S b c h
  let U := PolynomialModule.map ℝ S.subtype B
  let V := heatPolynomialModule_evalLp_Ioc_internal b c h U
  let size (e : M.directedFacetIndexInternal) := (a.nodeTriangle (M.val.leafNodes.get e.1)).estimatorSizeInternal
  let F (e : M.directedFacetIndexInternal) := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let Z (e : M.directedFacetIndexInternal) := planeNVBFEFacetJumpTimeInternal I M p B i e
  let energy (e : M.directedFacetIndexInternal) (t : ℝ) := size e*‖F e (PolynomialModule.eval t B)‖^2
  have single (e : M.directedFacetIndexInternal) : size e*‖Z e‖^2=∫ t in I.slab i,energy e t := by
    change size e*‖Z e‖^2=∫ t in I.slab i,size e*‖F e (PolynomialModule.eval t B)‖^2
    rw [integral_const_mul,normEnergy (Z e) _ (planeNVBFEFacetJumpTime_ae_internal I M p B i e)]
  have integrable (e : M.directedFacetIndexInternal) : IntegrableOn (energy e) (I.slab i) volume := by
    let ae := planeNVBFEFacetJumpTime_ae_internal I M p B i e
    have mem := (memLp_congr_ae ae).mp (Lp.memLp (Z e))
    exact (mem.integrable_norm_pow (p:=2) (by decide)).const_mul (size e)
  have point (t : ℝ) : (∑ e,energy e t) ≤ C*‖PolynomialModule.eval t U‖^2 := by
    rw [show PolynomialModule.eval t U=S.subtype (PolynomialModule.eval t B) from PolynomialModule.eval_map ℝ S.subtype B t]
    exact inverse a shape M (PolynomialModule.eval t B)
  change (∑ e,size e*‖Z e‖^2)≤ C*‖V‖^2
  simp_rw [single]
  have hV : ‖V‖^2 = ∫ t in I.slab i, ‖PolynomialModule.eval t U‖^2 :=
    normEnergy V _ (heatPolynomialModule_eval_memLp_Ioc_internal U b c h).coeFn_toLp
  rw [←integral_finsetSum _ (fun e _ => integrable e),hV,←integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun e _ => integrable e))
    (((heatPolynomialModule_eval_memLp_Ioc_internal U b c h).integrable_norm_pow (p:=2) (by decide)).const_mul C)
    (fun t => by simpa only [Finset.sum_apply] using point t)

/-- Integration of the directed jump inverse a shape on the physical time slab.
The positive constant is fixed before the mesh, slab and FE polynomial. -/
theorem PlaneNVBInitialV2.feFacetInverse_time_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount)
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M)),
      let S := planeNVBConformingFESubmoduleInternal p M
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      (∑ e : M.directedFacetIndexInternal,
        (a.nodeTriangle (M.val.leafNodes.get e.1)).estimatorSizeInternal *
          ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2) ≤
        C*‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B)‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feFacetInverse_time p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
