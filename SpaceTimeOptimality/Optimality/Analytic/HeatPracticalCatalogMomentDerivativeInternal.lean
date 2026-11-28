module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogDerivativeDefectInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentMapInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentDerivativeResidualInternal

/-! The actual catalog moment derivative residual paid by physical error and local price. -/
public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace Interval
namespace SpaceTimeOptimality.Optimality

theorem heatPracticalCatalogNode_momentDerivativeError_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (x : SpatialH10 n Ω)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (w : HeatAmbientXFTCIntersection n Ω T) (I : {q : ℝ × ℝ // q ∈ C}) :
    letI := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let hi := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
    let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1)
    let u := heatActualSolutionInternal n Ω T x f
    let v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.1
    let y : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
    let dv : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.2.val.2
    let dy : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
    let vI := ((Lp.memLp v).mono_measure hμ).toLp v
    let yI := ((Lp.memLp y).mono_measure hμ).toLp y
    let dvI := ((Lp.memLp dv).mono_measure hμ).toLp dv
    let dyI := ((Lp.memLp dy).mono_measure hμ).toLp dy
    let hμc : volume.restrict (Ioc I.val.1 I.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
      restrict_Ioo_eq_restrict_Ioc.symm.le.trans hμ
    let vc := ((Lp.memLp v).mono_measure hμc).toLp v
    let J := (spatialGelfandPivotCLMInternal n Ω).comp (spatialH10ValueContinuousInternal n Ω)
    let B := heatTemporalPolynomial_ofCoeffs k.val (heatPracticalCatalogNodeDataInternal hC v f hf I).1
    let BD := PolynomialModule.map ℝ J.toLinearMap B
    let dBD := (heatTemporalPolynomial_eval_memLp_internal
      (heatPolynomialModuleDerivativeInternal BD) I.val.1 I.val.2).toLp
      (fun t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal BD))
    ‖dvI-dBD‖^2 ≤
      8*(1+heatTemporalInverseSquaredConstantInternal k.val)*(‖dvI-dyI‖^2+‖vI-yI‖^2+
        ((heatPracticalCatalogNodeDataInternal hC v f hf I).2 : ℝ)) := by

  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro hi hμ u v y dv dy vI yI dvI dyI hμc vc J B BD dBD
  let a := I.val.1
  let b := I.val.2
  have hab : a < b := hi.2.1
  have hcc : Icc a b ⊆ Icc 0 T.val := Icc_subset_Icc hi.1 hi.2.2.1
  obtain ⟨H,hHc,hHe,hHi⟩ := w.val.2.property
  have hrep : H =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => J (v t) := by
    have he : (show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from
        w.val.2.val.1) = heatTimePivotLpInternal n Ω T v := w.property
    filter_upwards [hHe,heatTimePivotLpInternal_coeFn_ae_internal n Ω T v] with t h1 h2
    exact h1.trans ((congrArg
      (fun z : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) => z t) he).trans h2)
  have hdom : volume.restrict (Ioo a b) ≤ volume.restrict (Ioc a b) :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  have hFTC : HasSlabLoadDerivativeInternal (fun t => (J.compLp vc) t) a b dvI := by
    refine ⟨H,hHc.mono hcc,?_,?_⟩
    · filter_upwards [hrep.filter_mono (ae_mono hμ),
        (J.coeFn_compLp vc).filter_mono (ae_mono hdom),
        (((Lp.memLp v).mono_measure hμc).coeFn_toLp).filter_mono (ae_mono hdom)] with t h1 h2 h3
      change vc t=v t at h3
      exact h1.trans ((congrArg J h3).symm.trans h2.symm)
    · intro s hs t ht
      have hh := hHi s (hcc hs) t (hcc ht)
      have hsub : Ι s t ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
      have hme : volume.restrict (Icc a b) = volume.restrict (Ioo a b) :=
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
      have hder : (fun z => dvI z) =ᵐ[volume.restrict (Icc a b)] fun z => dv z := by
        rw [hme]
        exact ((Lp.memLp dv).mono_measure hμ).coeFn_toLp
      have he := intervalIntegral.integral_congr_ae_restrict
        (hder.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)))
      exact hh.trans he.symm
  have hmoment := heatPracticalCatalogNode_isMomentOn_internal hC v f hf I
  have hmap : IsHeatTimeMomentOnInternal a b hab k.val (J.compLp vc) BD :=
    heatTimeMomentOn_mapCLM_internal hmoment J
  have hm : ‖dvI-dBD‖^2 ≤ 2*(1+heatTemporalInverseSquaredConstantInternal k.val)*
      ‖dvI-heatHilbertSlabPolynomialProjection_internal (k.val-1) a b hab dvI‖^2 :=
    heatTimeMomentOn_derivative_residual_sq_le_internal a b hab k.val (by omega)
      (J.compLp vc) BD hmap dvI hFTC
  have hp := heatPracticalCatalogNode_derivativeDefect_internal hC x f hf w I
  have hc : 0 ≤ 2*(1+heatTemporalInverseSquaredConstantInternal k.val) := by
    have := (heatTemporalInverseSquaredConstantInternal_pos k.val).le
    positivity
  calc
    _ ≤ 2*(1+heatTemporalInverseSquaredConstantInternal k.val)*
      ‖dvI-heatHilbertSlabPolynomialProjection_internal (k.val-1) a b hab dvI‖^2 := hm
    _ ≤ 2*(1+heatTemporalInverseSquaredConstantInternal k.val)*
      (4*(‖dvI-dyI‖^2+‖vI-yI‖^2+((heatPracticalCatalogNodeDataInternal hC v f hf I).2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hp hc
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
