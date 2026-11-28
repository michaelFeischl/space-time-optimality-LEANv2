module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleCoreTrialInternal

/-! A single projected residual polynomial supplies the local and
global Dirichlet tests of the true fixed-time comparison trial. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

private theorem core_polynomial_mem (p : {q : ℕ // 1≤q})
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : PlaneNVBNode r) (hz : z∈M.val.leafNodes)
    (u d : planeNVBConformingFESubmoduleInternal p M) (f : SpatialL2 ⟨2,by decide⟩ Ω) :
    let t := a.nodeTriangle z
    let F := M.cellL2RestrictionInternal z hz f
    t.searchValueProjectorInternal p.val F - M.cellL2RestrictionInternal z hz d.val.value.val +
      M.cellCoordinateLaplacianLp_internal p z hz u ∈ (t.searchPolynomialMapInternal p.val).range := by
  intro t F
  apply Submodule.add_mem
  · apply Submodule.sub_mem _ (t.searchValueProjector_spec_internal p.val F).1
    exact ⟨M.cellPolynomialLinear_internal p z hz d,(M.searchCellValue_eq_polynomial_internal p z hz d).symm⟩
  · let q := M.cellPolynomialLinear_internal p z hz u
    refine ⟨⟨heatCellCoordinateLaplacianInternal 2 q.val,planeNVBSearchCell_laplacian_mem_polynomials_internal q⟩,?_⟩
    apply Lp.ext
    exact (t.searchPolynomialMap_ae_internal p.val _).trans (M.cellCoordinateLaplacianLp_ae_internal p z hz u).symm

theorem exists_shape_uniform_cellBubble_coreTrialH10Energy (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : PlaneNVBNode r)
      (hz : z∈M.val.leafNodes) (W : PolynomialModule ℝ (SpatialH10 ⟨2,by decide⟩ Ω))
      {T : {t : ℝ // 0<t}} (f : Lp (SpatialL2 ⟨2,by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) (s : ℝ),
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
      let b := PolynomialModule.eval s B
      let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
      let F := M.cellL2RestrictionInternal z hz (f s)
      let ρ := t.searchValueProjectorInternal p.val F-M.cellL2RestrictionInternal z hz d.val.value.val+
        M.cellCoordinateLaplacianLp_internal p z hz b
      ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree≤p.val ∧
      ⇑ρ =ᵐ[volume.restrict K] (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) P) ∧
      ∀ (D : Opens NVBPlane), (D = ⟨interior K,isOpen_interior⟩ ∨ D = Ω) →
      ∃ (w : SpatialH10 ⟨2, by decide⟩ D)
        (v : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
        (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
        w.value.val=v ∧ w.gradient ⟨2, by decide⟩ D=G ∧
        ⇑v =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator (fun x => t.cellBubbleInternal x*ρ x) ∧
        ⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator
          (gradient (fun y => t.cellBubbleInternal y * MvPolynomial.eval (fun j => y j) P)) ∧
        volume.real K * ‖G‖^2 ≤ C * ‖ρ‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_projectedH10Energy p.val σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a hb hshape
  specialize h a hshape
  intro M z hz W T f s t K B b d F ρ
  obtain ⟨P,hP,eP,htest⟩ := h z ρ (core_polynomial_mem p M z hz b d (f s))
  refine ⟨P,hP,eP,?_⟩
  rintro D (rfl|rfl)
  · exact htest _ Subset.rfl (t.triangle.isCompact_closedInterior.isBounded.subset interior_subset)
  · exact htest _ (M.cell_interior_nonempty_subset_domain_internal z hz).2 a.property.1.2.1

theorem planeNVBCellBubble_coreTrialH10Energy_internal [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (z : PlaneNVBNode r)
      (hz : z∈M.val.leafNodes) (W : PolynomialModule ℝ (SpatialH10 ⟨2,by decide⟩ Ω))
      {T : {t : ℝ // 0<t}} (f : Lp (SpatialL2 ⟨2,by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) (s : ℝ),
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
      let b := PolynomialModule.eval s B
      let d := PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal B)
      let F := M.cellL2RestrictionInternal z hz (f s)
      let ρ := t.searchValueProjectorInternal p.val F-M.cellL2RestrictionInternal z hz d.val.value.val+
        M.cellCoordinateLaplacianLp_internal p z hz b
      ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree≤p.val ∧
      ⇑ρ =ᵐ[volume.restrict K] (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) P) ∧
      ∀ (D : Opens NVBPlane), (D = ⟨interior K,isOpen_interior⟩ ∨ D = Ω) →
      ∃ (w : SpatialH10 ⟨2, by decide⟩ D)
        (v : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
        (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
        w.value.val=v ∧ w.gradient ⟨2, by decide⟩ D=G ∧
        ⇑v =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator (fun x => t.cellBubbleInternal x*ρ x) ∧
        ⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator
          (gradient (fun y => t.cellBubbleInternal y * MvPolynomial.eval (fun j => y j) P)) ∧
        volume.real K * ‖G‖^2 ≤ C * ‖ρ‖^2 := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_coreTrialH10Energy p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
