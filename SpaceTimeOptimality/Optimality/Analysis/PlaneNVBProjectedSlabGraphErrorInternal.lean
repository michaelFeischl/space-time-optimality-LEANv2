module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferCoreDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal

/-! Graph error of the core projection on one physical time slab. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem integral_triangle_sq {H : Type*} [NormedAddCommGroup H] {μ : Measure ℝ}
    (f g h : ℝ → H) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ t, ‖f t-h t‖^2 ∂μ) ≤ 2*((∫ t, ‖f t-g t‖^2 ∂μ)+(∫ t, ‖g t-h t‖^2 ∂μ)) := by
  have hfg : Integrable (fun t => ‖f t-g t‖^2) μ := (hf.sub hg).integrable_norm_pow (p:=2) (by decide)
  have hgh : Integrable (fun t => ‖g t-h t‖^2) μ := (hg.sub hh).integrable_norm_pow (p:=2) (by decide)
  rw [← integral_add hfg hgh,← integral_const_mul]
  apply integral_mono ((hf.sub hh).integrable_norm_pow (p:=2) (by decide)) ((hfg.add hgh).const_mul 2)
  intro t
  change ‖f t-h t‖^2 ≤ 2*(‖f t-g t‖^2+‖g t-h t‖^2)
  have tri : ‖f t-h t‖ ≤ ‖f t-g t‖+‖g t-h t‖ := by
    simpa only [dist_eq_norm] using dist_triangle (f t) (g t) (h t)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) tri 2,sq_nonneg (‖f t-g t‖-‖g t-h t‖)]

/-- Projecting the comparison polynomial onto a spatial core adds a uniformly
bounded multiple of its spatial projection error to the squared local graph error. -/
theorem planeNVBSpatialTransfer_projectedSlabError_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (sz : PlaneNVBLocalScottZhangFamilyInternal a p)
    (Cr : {c : ℝ // 0<c}) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (diam : ∀ l : Fin M.val.leafNodes.length,
      Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior^2 ≤ Cr.val*I.slabLength i)
    (W : PolynomialModule ℝ (SpatialH10 n₂ Ω)) (hW : ∀ l,k<l → W.coeff l=0)
    (u : HeatAmbientXFTCIntersection n₂ Ω T) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
    let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let E := PolynomialModule.map ℝ
      (ContinuousLinearMap.id ℝ _ - M.localAmbientMassProjectorInternal p).toLinearMap W
    let N := (planeNVBLocalPivotConstantInternal a p sz * Cr.val)^2*heatTemporalInverseSquaredConstantInternal k
    (∫ t in I.slab i, ‖dy t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val‖^2 +
      ‖y t-(PolynomialModule.eval t B).val‖^2) ≤
      2*(∫ t in I.slab i, ‖dy t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W))‖^2 +
        ‖y t-PolynomialModule.eval t W‖^2) +
      2*(1+N)*‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ) E‖^2 := by
  intro J y dy B E N
  letI : InnerProductSpace ℝ (SpatialH10Dual n₂ Ω) := spatialH10DualRieszInnerInternal _ _
  let l := I.cut i.castSucc
  let r₁ := I.cut i.succ
  let hab := I.cut_strictMono i.castSucc_lt_succ
  let μ := volume.restrict (I.slab i)
  let μT := volume.restrict (Ioo 0 T.val)
  have hμ : μ ≤ μT := by
    change volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val)
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  let inc := (planeNVBConformingFESubmoduleInternal p M).subtypeL
  let DW := heatPolynomialModuleDerivativeInternal W
  let DB := heatPolynomialModuleDerivativeInternal B
  let DE := heatPolynomialModuleDerivativeInternal E
  let w (t : ℝ) := PolynomialModule.eval t W
  let b (t : ℝ) := inc (PolynomialModule.eval t B)
  let dw (t : ℝ) := J (PolynomialModule.eval t DW)
  let db (t : ℝ) := J (inc (PolynomialModule.eval t DB))
  have hw : MemLp w 2 μ := heatPolynomialModule_eval_memLp_Ioc_internal W l r₁ hab
  have hb : MemLp b 2 μ := inc.comp_memLp' (heatPolynomialModule_eval_memLp_Ioc_internal B l r₁ hab)
  have hdw : MemLp dw 2 μ := J.comp_memLp' (heatPolynomialModule_eval_memLp_Ioc_internal DW l r₁ hab)
  have hdb : MemLp db 2 μ := (J.comp inc).comp_memLp' (heatPolynomialModule_eval_memLp_Ioc_internal DB l r₁ hab)
  have hy := (Lp.memLp y).mono_measure hμ
  have hdy := (Lp.memLp dy).mono_measure hμ
  have ev (t : ℝ) : PolynomialModule.eval t E = w t-b t := by
    have e := PolynomialModule.eval_map ℝ (ContinuousLinearMap.id ℝ _-M.localAmbientMassProjectorInternal p).toLinearMap W t
    have q := PolynomialModule.eval_map ℝ (M.massProjectorInternal p).toLinearMap W t
    change _ = w t - inc (PolynomialModule.eval t B)
    rw [show PolynomialModule.eval t B = _ from q]
    exact e
  have deriv (t : ℝ) : J (PolynomialModule.eval t DE) = dw t-db t := by
    have h := heatPolynomialModule_hasDerivAt_eval_internal E t
    rw [funext ev] at h
    have hv := (heatPolynomialModule_hasDerivAt_eval_internal W t).sub
      (inc.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal B t))
    exact (congrArg J (h.unique hv)).trans (map_sub J _ _)
  let energy := ‖heatPolynomialModule_evalLp_Ioc_internal l r₁ hab E‖^2
  have hval : (∫ t, ‖w t - b t‖^2 ∂μ) = energy := by
    rw [show energy = _ from oneDimDirichletPolynomial_evalLp_sq_internal l r₁ hab E,
      intervalIntegral.integral_of_le hab.le]
    exact integral_congr_ae (.of_forall fun t => congrArg (fun v => ‖v‖^2) (ev t).symm)
  have hder : (∫ t, ‖dw t - db t‖^2 ∂μ) ≤ N * energy := by
    have core := planeNVBSpatialTransfer_coreDerivative_internal p sz Cr.val Cr.property.le M l r₁ hab diam k W hW
    have eq := oneDimDirichletPolynomial_compLp_sq_internal l r₁ hab J DE
    rw [intervalIntegral.integral_of_le hab.le] at eq
    have he : (∫ t, ‖dw t - db t‖^2 ∂μ) = ‖J.compLp (heatPolynomialModule_evalLp_Ioc_internal l r₁ hab DE)‖^2 :=
      (integral_congr_ae (.of_forall fun t => congrArg (fun v => ‖v‖^2) (deriv t).symm)).trans eq.symm
    exact he.le.trans core
  have hv := integral_triangle_sq y w b hy hw hb
  have hd := integral_triangle_sq dy dw db hdy hdw hdb
  change (∫ t, ‖dy t-db t‖^2+‖y t-b t‖^2 ∂μ) ≤ 2*(∫ t, ‖dy t-dw t‖^2+‖y t-w t‖^2 ∂μ)+2*(1+N)*energy
  rw [integral_add (f:=fun t => ‖dy t-db t‖^2) (g:=fun t => ‖y t-b t‖^2)
    ((hdy.sub hdb).integrable_norm_pow (p:=2) (by decide)) ((hy.sub hb).integrable_norm_pow (p:=2) (by decide)),
    integral_add (f:=fun t => ‖dy t-dw t‖^2) (g:=fun t => ‖y t-w t‖^2)
    ((hdy.sub hdw).integrable_norm_pow (p:=2) (by decide)) ((hy.sub hw).integrable_norm_pow (p:=2) (by decide))]
  rw [hval] at hv
  linarith only [hv,hd,hder]

end SpaceTimeOptimality.Optimality
