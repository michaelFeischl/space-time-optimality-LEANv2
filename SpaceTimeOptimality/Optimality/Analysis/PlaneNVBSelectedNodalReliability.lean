module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBNodalFluxReliability
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedNodalIndicator
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFESelectedResidualInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRefinedLeafStatusInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal

/-! Spatial residual reliability for the selected Galerkin solution at early
Radau nodes and at the coarser outgoing endpoint. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- One spatial reliability constant works at every Radau node, using the
physical node mesh to test orthogonality and the active mesh to measure
the volume residual and flux jumps. -/
theorem planeNVB_shape_selected_nodal_reliability
    (σ : ℝ) (hσ : 1 ≤ σ) (p : {q : ℕ // 1≤q})
    (G : ℝ) (hG : 0 < G) :
    ∃ K : ℝ,0<K ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      (∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        ∃ J : SpatialH10 n₂ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
          ∀ z, M.fullInvDiameterMassNormInternal (z.value.val-(J z).val.value.val)+‖J z‖ ≤ G*‖z‖) →
      ∀ {T : {s : ℝ // 0<s}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ) (x : SpatialH10 n₂ Ω)
      (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (i : Fin Q.time.slabCount) (l : Fin (j+2)),
      let I := Q.time
      let t := I.rightRadauNode i j l
      let P := (planeNVB_projectedTime_existsUnique_internal I Q.spatial j p x hx f).choose i
      let F := PolynomialModule.eval t (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
      let d := (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val
      ‖planeNVBFacetDualResidualInternal Ω F d (PolynomialModule.eval t P)‖^2 ≤
        K*∑ n,Q.selectedNodalSpatialIndicatorSq p j x hx f i l n := by
  obtain ⟨K,hK,all⟩ := planeNVB_shape_nodal_galerkin_reliability σ hσ p G hG
  refine ⟨K,hK,?_⟩
  intro Ω r a bounded shape family T Q j x hx f i l I t P F d
  let N := Q.spatial i
  let D := planeNVBReducedSpatialInternal I Q.spatial i
  let B := planeNVBProjectedTimeFELiftInternal I Q.spatial j p x hx f i
  let U := PolynomialModule.eval t B
  let L : StrongDual ℝ (SpatialH10 n₂ Ω) := planeNVBFacetDualResidualInternal Ω F d (PolynomialModule.eval t P)
  let red := planeNVBReducedCellIndexInternal I Q.spatial i
  let last := Fin.last (j+1)
  let h (n : Fin N.val.leafNodes.length) := if l=last then (a.nodeTriangle (D.val.leafNodes.get (red n))).estimatorSizeInternal
    else (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
  have ev : U.val=PolynomialModule.eval t P := (planeNVBProjectedTimeFELift_spec_internal I Q.spatial j p x hx f i).2.1 t
  have der : (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val.value.val=d :=
    congrArg (fun z : SpatialH10 n₂ Ω => z.value.val) (planeNVBProjectedTimeFELift_derivative_internal I Q.spatial j p x hx f i t)
  let selected := if l=last then D else N
  have orth (z : planeNVBConformingFESubmoduleInternal p selected) : L z.val=0 := by
    have sz := planeNVB_selected_nodal_residual_subtract I Q.spatial j p x hx f i l z.val z
    rw [sub_self] at sz
    change (show StrongDual ℝ (SpatialH10 n₂ Ω) from spatialGelfandPivotCLMInternal n₂ Ω F) z.val -
      (show StrongDual ℝ (SpatialH10 n₂ Ω) from spatialGelfandPivotCLMInternal n₂ Ω d) z.val -
      (show StrongDual ℝ (SpatialH10 n₂ Ω) from heatVariationalLaplacianInternal n₂ Ω (PolynomialModule.eval t P)) z.val=0
    rw [spatialGelfandPivotCLMInternal_apply_apply,spatialGelfandPivotCLMInternal_apply_apply,heatVariationalLaplacianInternal_apply]
    have zeroValue : (0 : SpatialH10 n₂ Ω).value.val=0 := rfl
    simpa only [zeroValue,← spatialH10GradientLinear_apply,map_zero,inner_zero_right,sub_zero] using sz
  have each (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (history : ∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
      (b : planeNVBConformingFESubmoduleInternal p M) (same : b.val=U.val)
      (test : ∀ z : planeNVBConformingFESubmoduleInternal p M,L z.val=0)
      (size : ∀ n,(a.nodeTriangle (M.val.leafNodes.get (M.fineCell_coarseParentInternal N history n))).estimatorSizeInternal=h n) :
      ‖L‖^2 ≤ K*∑ n,Q.selectedNodalSpatialIndicatorSq p j x hx f i l n := by
    have fine : M.coreFEFineLiftInternal N p history b=U := Subtype.ext same
    have lb : planeNVBFacetDualResidualInternal Ω F d b.val=L := congrArg _ (same.trans ev)
    have bd := all a shape family M N history b F d (fun z => by rw [lb]; exact test z)
    dsimp only at bd
    simp only [fine,lb,size] at bd
    refine bd.trans_eq (congrArg (K*·) ?_)
    rw [N.directedFacet_sum_eq_nested_internal,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => congrArg (fun v => h n^2*‖N.facetCellResidualInternal p n U F v‖^2+
      ∑ d : Fin 3,∑ s : N.facetNeighborsInternal n d,h n*‖N.facetFluxJumpInternal p n d s U‖^2) der.symm
  by_cases endpoint : l=last
  · have hist := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (Q.reduced_refines_adjacent_internal i i (.inl rfl))
    have val : U.val∈planeNVBConformingFESubmoduleInternal p D := by
      have eql : t=I.cut i.succ := by rw [show t=I.rightRadauNode i j l from rfl,endpoint,I.rightRadauNode_last]
      change (PolynomialModule.eval t B).val∈_
      rw [eql]
      exact (planeNVBProjectedTimeFELift_spec_internal I Q.spatial j p x hx f i).2.2
    apply each D hist ⟨U.val,val⟩ rfl
    · intro z
      have eq : selected=D := ite_eq_left endpoint
      exact orth ⟨z.val,by rw [eq]; exact z.property⟩
    · intro n
      have owner := (planeNVBReducedCellIndex_characterization I Q.spatial i n _).mp
        (D.fineCell_coarseParent_contains_internal N hist n)
      simp only [h,ite_eq_left endpoint,owner,red]
  · let hist (z : PlaneNVBNode r) (hz : PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path) := hz
    apply each N hist U rfl
    · intro z
      have eq : selected=N := ite_eq_right endpoint
      exact orth ⟨z.val,by rw [eq]; exact z.property⟩
    · intro n
      have owner : N.fineCell_coarseParentInternal N hist n=n :=
        (N.fineCell_coarseParent_existsUnique_internal N hist n).unique (N.fineCell_coarseParent_contains_internal N hist n) (Subset.rfl)
      simp only [h,ite_eq_right endpoint,owner]

/-- The selected nodal reliability estimate on one fixed forest. -/
theorem planeNVB_selected_nodal_spatial_reliability
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q})
    (spatial : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ K : ℝ,0<K ∧ ∀ {T : {s : ℝ // 0<s}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ) (x : SpatialH10 n₂ Ω)
      (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (i : Fin Q.time.slabCount) (l : Fin (j+2)),
      let I := Q.time
      let t := I.rightRadauNode i j l
      let P := (planeNVB_projectedTime_existsUnique_internal I Q.spatial j p x hx f).choose i
      let F := PolynomialModule.eval t (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
      let d := (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val
      ‖planeNVBFacetDualResidualInternal Ω F d (PolynomialModule.eval t P)‖^2 ≤
        K*∑ n,Q.selectedNodalSpatialIndicatorSq p j x hx f i l n := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨G,hG,family⟩ := spatial
  obtain ⟨K,hK,bound⟩ := planeNVB_shape_selected_nodal_reliability σ hσ p G hG
  refine ⟨K,hK,bound a shape (fun M => ?_)⟩
  obtain ⟨J,hJ⟩ := family M
  exact ⟨J,fun z => by rw [M.fullInvDiameterMassNorm_eq_internal]; exact hJ z⟩

end SpaceTimeOptimality.Optimality
