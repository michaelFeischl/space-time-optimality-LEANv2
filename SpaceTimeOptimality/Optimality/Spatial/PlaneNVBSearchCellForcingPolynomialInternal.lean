module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismVolumeResidualInternal

/-! The physical trial forcing u′−Δu is spatially polynomial of total
degree at most p on each fine leaf at each time. -/

public section

open Set MeasureTheory TopologicalSpace MvPolynomial

namespace SpaceTimeOptimality.Optimality

private theorem pderiv_mem_totalDegree {p : ℕ} {q : MvPolynomial (Fin 2) ℝ}
    (hq : q∈restrictTotalDegree (Fin 2) ℝ p) (i : Fin 2) :
    pderiv i q∈restrictTotalDegree (Fin 2) ℝ p := by
  intro m hm
  change m∈(pderiv i q).support at hm
  have h : m+Finsupp.single i 1∈q.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have hq' : (m+Finsupp.single i 1).sum (fun _ v => v)≤p := hq h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hq'
  exact (Nat.le_add_right _ _).trans hq'

theorem planeNVBSearchCell_laplacian_mem_polynomials_internal {p : ℕ}
    (q : restrictTotalDegree (Fin 2) ℝ p) :
    heatCellCoordinateLaplacianInternal 2 q.val∈restrictTotalDegree (Fin 2) ℝ p := by
  change (∑ i : Fin 2,pderiv i (pderiv i q.val))∈_
  exact Submodule.sum_mem _ fun i _ => pderiv_mem_totalDegree (pderiv_mem_totalDegree q.property i) i

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

theorem PlaneNVBMeshV2.searchCellValue_eq_polynomial_internal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (n : PlaneNVBNode r)
    (hn : n∈M.val.leafNodes) (u : planeNVBConformingFESubmoduleInternal p M) :
    M.cellL2RestrictionInternal n hn u.val.value.val=
      (a.nodeTriangle n).searchPolynomialMapInternal p.val (M.cellPolynomialLinear_internal p n hn u) := by
  let C := (a.nodeTriangle n).triangle.closedInterior
  have h : volume.restrict C≤(volume.restrict (Ω : Set NVBPlane)).restrict C := by
    calc
      _ = (volume.restrict C).restrict C := (Measure.restrict_restrict_of_subset Subset.rfl).symm
      _ ≤ _ := Measure.restrict_mono_measure (M.leaf_volume_restrict_le_domain_internal n hn) C
  apply Lp.ext
  apply (M.cellL2Restriction_ae_internal n hn _).trans
  exact ((Filter.Germ.coe_eq.mp (M.cellPolynomialLinear_germ_internal p n hn u).symm).filter_mono (ae_mono h)).trans
    ((a.nodeTriangle n).searchPolynomialMap_ae_internal p.val _).symm

variable [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : PlaneNVBNode r) (hn : n∈(M i).val.leafNodes)

theorem planeNVBSearchCellFineForcing_mem_internal (t : ℝ) :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    let R := (M i).cellL2RestrictionInternal n hn
    R (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))))-
      (M i).cellCoordinateLaplacianLp_internal p n hn (PolynomialModule.eval t W)∈
        ((a.nodeTriangle n).searchPolynomialMapInternal p.val).range := by
  intro P W R
  let S := planeNVBConformingFESubmoduleInternal p (M i)
  let u := PolynomialModule.eval t W
  let d := PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W)
  have he := (planeNVBProjectedTimeFELift_spec_internal I M j p x hx f i).2.1
  have hd : PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))=d.val := by
    apply (heatPolynomialModule_hasDerivAt_eval_internal (P i) t).unique
    rw [← funext he]
    exact S.subtypeL.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal W t)
  apply Submodule.sub_mem
  · refine ⟨(M i).cellPolynomialLinear_internal p n hn d,?_⟩
    rw [hd]
    exact ((M i).searchCellValue_eq_polynomial_internal p n hn d).symm
  · let q := (M i).cellPolynomialLinear_internal p n hn u
    refine ⟨⟨heatCellCoordinateLaplacianInternal 2 q.val,planeNVBSearchCell_laplacian_mem_polynomials_internal q⟩,?_⟩
    apply Lp.ext
    exact ((a.nodeTriangle n).searchPolynomialMap_ae_internal p.val _).trans
      ((M i).cellCoordinateLaplacianLp_ae_internal p n hn u).symm

end SpaceTimeOptimality.Optimality
