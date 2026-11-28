module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTemporalIndicatorEfficiency
public import SpaceTimeOptimality.Optimality.Analytic.HeatNodalResidualReliability
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetResidualCellsInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingProjectedLoadInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqAeOnIntervalInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal

/-! Reliability of the true heat residual in terms of the source temporal
indicator and the physical dual residual at every selected Radau node. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- Exact temporal oscillation and nodal residual decomposition for an arbitrary
planar trial, before bounding the nodal dual norm by volume and face terms. -/
theorem PlaneNVBSpaceTimeMeshV2.originalResidual_sq_le_temporal_add_nodes
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {d : ℕ // 1≤d}) (j : ℕ)
    (P : Q.trialStageInternal p ⟨j+2,Nat.le_add_left 2 j⟩)
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₂ Ω T Q.time f) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let I := Q.time
    let trial i := (⟨P.val i,P.property.1 i⟩ :
      {q : PolynomialModule ℝ (SpatialH10 n₂ Ω) // ∀ m,j+2<m → q.coeff m=0})
    let v := (Q.trialStageAmbientInternal p k P).2
    let pivot := spatialGelfandPivotCLMInternal n₂ Ω
    let A := heatVariationalLaplacianInternal n₂ Ω
    let res := pivot.compLp f -
      ((show Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from v.val.2.val.2)+A.compLp v.val.1)
    ‖res‖^2 ≤ 75*(∑ i,(heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω I j i (trial i) f hf).val) +
      3*(∑ i,∑ l,let t := I.rightRadauNode i j l
             let rule := I.rightRadauSelectedPhysicalRuleAllInternal i j
             let F := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
             let d := PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))
             rule.weight l*‖planeNVBFacetDualResidualInternal Ω (PolynomialModule.eval t F)
               d.value.val (PolynomialModule.eval t (P.val i))‖^2) := by
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro k I trial v pivot A res
  let J := pivot.comp (spatialH10ValueContinuousInternal n₂ Ω)
  rw [I.norm_sq_sum_open_restrictions_internal res,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let left := I.cut i.castSucc
  let right := I.cut i.succ
  let mu := volume.restrict (Ioo left right)
  let h := I.cut_strictMono i.castSucc_lt_succ
  let F := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
  let fd := pivot.compLp (heatRestrictLoadToSlab n₂ Ω T I f i)
  let Z := PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal (P.val i))+
    PolynomialModule.map ℝ A.toLinearMap (P.val i)
  let evalLp (W : PolynomialModule ℝ (SpatialH10Dual n₂ Ω)) := (heatTemporalPolynomial_eval_memLp_internal W left right).toLp
    (fun t => PolynomialModule.eval t W)
  let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+2) left right h fd).choose
  let fPoly := heatTemporalPolynomial_ofCoeffs (j+2) c
  have fRep : ⇑fd =ᵐ[mu] fun t => pivot (f t) :=
    by
      filter_upwards [pivot.coeFn_compLp (heatRestrictLoadToSlab n₂ Ω T I f i),
        heatRestrictLoadToSlab_ae n₂ Ω T I f i] with t ht hft
      exact ht.trans (congrArg pivot hft)
  have hdata : I.overlayOpenRestrictInternal i (pivot.compLp f) = fd := by
    apply Lp.ext
    have le := heatTimeSlabMeasure_le_global_internal T I i
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (pivot.compLp f)).mono_measure le),
      (pivot.coeFn_compLp f).filter_mono (ae_mono le),fRep] with t hr ht hf'
    exact hr.trans (ht.trans hf'.symm)
  have hlocal : I.overlayOpenRestrictInternal i res = fd-evalLp Z := by
    dsimp only [res]
    rw [I.overlayOpenRestrict_sub_internal,hdata,Q.slabHeatOperator_eq p k P i]
  have hpoly : fPoly=PolynomialModule.map ℝ pivot.toLinearMap F := by
    apply heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal _ _ left right h
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have eqP := (heatHilbertSlabPolynomial_coefficients_eq_projection_iff_internal (j+2) left right h fd c).mpr
      (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+2) left right h fd).choose_spec.1
    have hc : ⇑(heatHilbertSlabPolynomialEvalLp_internal (j+2) left right c)=ᵐ[mu]
      (fun t => PolynomialModule.eval t fPoly) := (heatTemporalPolynomial_eval_memLp_internal fPoly left right).coeFn_toLp
    rw [eqP] at hc
    exact hc.symm.trans (heatTemporalProjectLoadOnSlab_dual_test_internal n₂ Ω T I (j+2) f i).2.1
  have high (m : ℕ) (hm : j+1<m) : Z.coeff m = A ((P.val i).coeff m) := by
    change J ((heatPolynomialModuleDerivativeInternal (P.val i)).coeff m)+A ((P.val i).coeff m)=_
    rw [heatPolynomialModuleDerivative_coeff_eq_zero _ (j+1) (trial i).property m hm,map_zero,zero_add]
  have hd : ‖I.radauPolynomialDefectLpInternal i j Z‖^2 =
      ‖heatPhysicalSourceGradientDefectInternal n₂ Ω I j i (trial i)‖^2 := by
    refine (I.radauPolynomialDefectLpInternal_norm_sq i j Z).trans (Eq.trans ?_
      ((I.radauPolynomialDefectLpInternal_norm_sq i j (P.val i)).symm.trans
        (heatPhysicalSourceGradientDefect_norm_sq I j i (trial i)).symm))
    rw [high _ (by omega)]
    exact congrArg (fun z : ℝ => _*z^2) (heatVariationalLaplacian_norm_eq_internal n₂ Ω _)
  have eqNode (t : ℝ) : PolynomialModule.eval t fPoly-PolynomialModule.eval t Z =
      planeNVBFacetDualResidualInternal Ω (PolynomialModule.eval t F)
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
        (PolynomialModule.eval t (P.val i)) := by
    have force := (congrArg (PolynomialModule.eval t) hpoly).trans
      (PolynomialModule.eval_map ℝ pivot.toLinearMap F t)
    have op : PolynomialModule.eval t Z =
        J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))) +
        A (PolynomialModule.eval t (P.val i)) :=
      (map_add (PolynomialModule.eval t) _ _).trans (congrArg₂ (·+·)
        (PolynomialModule.eval_map ℝ J.toLinearMap _ t) (PolynomialModule.eval_map ℝ A.toLinearMap _ t))
    exact (congrArg₂ (·-·) force op).trans (sub_add_eq_sub_sub ..)
  let η := heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω I j i (trial i) f hf
  obtain ⟨g,hg,he⟩ := (heatPhysicalSourceTemporalIndicatorSq_existsUnique n₂ Ω I j i (trial i) f hf).choose_spec.1
  obtain ⟨u,hu,ae,inc⟩ := hg
  let osc := heatSlabDataOscillationInternal j left right h g
  have ho : 0≤osc := heatSlabDataOscillationInternal_nonneg ..
  have rhs := I.norm_residual_le_data_defect_nodal i j fd g ⟨u,hu,ae.trans fRep.symm,inc⟩ Z
    (fun m hm => (high m (by omega)).trans (by rw [(trial i).property m hm,map_zero]))
  let w := (I.rightRadauSelectedPhysicalRuleAllInternal i j).weight
  let node := I.rightRadauNode i j
  let nodal := ∑ l,w l*‖PolynomialModule.eval (node l) fPoly-PolynomialModule.eval (node l) Z‖^2
  have hn : 0≤nodal := Finset.sum_nonneg fun l _ => mul_nonneg
    ((I.rightRadauSelectedPhysicalRuleAllInternal i j).weight_pos l).le (sq_nonneg _)
  change ‖fd-evalLp Z‖ ≤ 5*Real.sqrt osc+‖I.radauPolynomialDefectLpInternal i j Z‖+Real.sqrt nodal at rhs
  have temporal : η.val = ‖I.radauPolynomialDefectLpInternal i j Z‖^2+osc :=
    he.trans (congrArg (·+osc) hd.symm)
  have pooled : ‖fd-evalLp Z‖^2 ≤ 75*η.val+3*nodal := by
    rw [temporal]
    have hs := pow_le_pow_left₀ (norm_nonneg _) rhs 2
    nlinarith only [hs,Real.sq_sqrt ho,Real.sq_sqrt hn,
      sq_nonneg (5*Real.sqrt osc-‖I.radauPolynomialDefectLpInternal i j Z‖),
      sq_nonneg (5*Real.sqrt osc-Real.sqrt nodal),
      sq_nonneg (‖I.radauPolynomialDefectLpInternal i j Z‖-Real.sqrt nodal),
      sq_nonneg ‖I.radauPolynomialDefectLpInternal i j Z‖]
  rw [hlocal]
  simpa only [nodal,eqNode] using pooled

end SpaceTimeOptimality.Optimality
