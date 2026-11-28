module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogMomentDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogCommonTimeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

/-! Broken graph error of actual catalog moments on a complete catalog path. -/
public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality


private theorem norm_sub_eq_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} (z q : Lp E 2 μ) (a b : ℝ → E)
    (hz : ⇑z =ᵐ[μ] a) (hq : ⇑q =ᵐ[μ] b) :
    ‖z-q‖^2 = ∫ t, ‖a t-b t‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub z q,hz,hq] with t hs ha hb
  rw [real_inner_self_eq_norm_sq,hs,Pi.sub_apply,ha,hb]

private theorem sum_error_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : {t : ℝ // 0 < t}} (A : TimePartition T)
    (v y : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    (∑ i : Fin A.slabCount, ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
      ‖v t-y t‖^2) = ‖v-y‖^2 := by
  have hμ i : volume.restrict (A.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T A i]
    exact heatTimeSlabMeasure_le_global_internal T A i
  refine Eq.trans ?_ (A.sum_slab_energy_of_ae_internal (v-y) (fun _ t => v t-y t)
    (fun i => (Lp.coeFn_sub v y).filter_mono (ae_mono (hμ i))))
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (A.cut_strictMono i.castSucc_lt_succ).le,
    integral_Ioc_eq_integral_Ioo]

theorem heatPracticalCatalogPath_graphError_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F A : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (hnode : ∀ i : Fin A.slabCount, (A.cut i.castSucc,A.cut i.succ) ∈ C)
    (x : SpatialH10 n Ω)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (w : HeatAmbientXFTCIntersection n Ω T) :
    letI := spatialH10DualRieszInnerInternal n Ω
    letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
    let u := heatActualSolutionInternal n Ω T x f
    let v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.1
    let y : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
    let dv : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) := w.val.2.val.2
    let dy : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
    let node := fun i : Fin A.slabCount =>
      (⟨(A.cut i.castSucc,A.cut i.succ),hnode i⟩ : {q : ℝ × ℝ // q ∈ C})
    let data := fun i => heatPracticalCatalogNodeDataInternal hC v f hf (node i)
    let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
    let J := (spatialGelfandPivotCLMInternal n Ω).comp (spatialH10ValueContinuousInternal n Ω)
    let BD := fun i => PolynomialModule.map ℝ J.toLinearMap (B i)
    (∑ i : Fin A.slabCount,
      ((∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
          ‖v t-PolynomialModule.eval t (B i)‖^2) +
       (∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
          ‖dv t-PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (BD i))‖^2))) ≤
      (9+8*heatTemporalInverseSquaredConstantInternal k.val)*
        (‖dv-dy‖^2+‖v-y‖^2+∑ i : Fin A.slabCount, ((data i).2 : ℝ)) := by

  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  intro u v y dv dy node data B J BD
  let Ed := fun i : Fin A.slabCount =>
    ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖dv t-dy t‖^2
  let Ev := fun i : Fin A.slabCount =>
    ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖v t-y t‖^2
  let c : ℝ := 8*(1+heatTemporalInverseSquaredConstantInternal k.val)
  have hdnonneg (i : Fin A.slabCount) : 0 ≤ Ed i := integral_nonneg fun _ => sq_nonneg _
  have hvnonneg (i : Fin A.slabCount) : 0 ≤ Ev i := integral_nonneg fun _ => sq_nonneg _
  have hlocal (i : Fin A.slabCount) :
      ((∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
          ‖v t-PolynomialModule.eval t (B i)‖^2) +
       (∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
          ‖dv t-PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (BD i))‖^2)) ≤
        (1+c)*(Ed i+Ev i+((data i).2 : ℝ)) := by
    let hi := hC.node_endpoint_bounds_internal (node i).val.1 (node i).val.2 (node i).property
    let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1)
    let rV := fun z : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) =>
      ((Lp.memLp z).mono_measure hμ).toLp z
    let rD := fun z : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) =>
      ((Lp.memLp z).mono_measure hμ).toLp z
    let D := heatPolynomialModuleDerivativeInternal (BD i)
    let dB := (heatTemporalPolynomial_eval_memLp_internal D (A.cut i.castSucc)
      (A.cut i.succ)).toLp (fun t => PolynomialModule.eval t D)
    have hd := heatPracticalCatalogNode_momentDerivativeError_internal hC x f hf w (node i)
    change ‖rD dv-dB‖^2 ≤ c*(‖rD dv-rD dy‖^2+‖rV v-rV y‖^2+((data i).2 : ℝ)) at hd
    have hed : ‖rD dv-rD dy‖^2 = Ed i :=
      norm_sub_eq_integral (rD dv) (rD dy) dv dy
        ((Lp.memLp dv).mono_measure hμ).coeFn_toLp
        ((Lp.memLp dy).mono_measure hμ).coeFn_toLp
    have hev : ‖rV v-rV y‖^2 = Ev i :=
      norm_sub_eq_integral (rV v) (rV y) v y
        ((Lp.memLp v).mono_measure hμ).coeFn_toLp
        ((Lp.memLp y).mono_measure hμ).coeFn_toLp
    have heB : ‖rD dv-dB‖^2 =
        ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
          ‖dv t-PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (BD i))‖^2 :=
      norm_sub_eq_integral (rD dv) dB dv (fun t => PolynomialModule.eval t D)
        ((Lp.memLp dv).mono_measure hμ).coeFn_toLp
        (heatTemporalPolynomial_eval_memLp_internal D (A.cut i.castSucc) (A.cut i.succ)).coeFn_toLp
    rw [hed,hev,heB] at hd
    have hv := heatPracticalCatalogNode_momentError_le_localPrice_internal hC v f hf (node i)
    change (∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
      ‖v t-PolynomialModule.eval t (B i)‖^2) ≤ ((data i).2 : ℝ) at hv
    have he := add_nonneg (hdnonneg i) (hvnonneg i)
    calc
      _ ≤ ((data i).2 : ℝ)+c*(Ed i+Ev i+((data i).2 : ℝ)) := add_le_add hv hd
      _ ≤ (Ed i+Ev i+((data i).2 : ℝ))+c*(Ed i+Ev i+((data i).2 : ℝ)) := by linarith
      _ = _ := by ring
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlocal i)
  rw [← Finset.mul_sum] at hs
  simp only [Finset.sum_add_distrib] at hs ⊢
  have hed : (∑ i, Ed i) = ‖dv-dy‖^2 := sum_error_integral A dv dy
  have hev : (∑ i, Ev i) = ‖v-y‖^2 := sum_error_integral A v y
  rw [hed,hev] at hs
  exact hs.trans_eq (by dsimp only [c]; ring)

end SpaceTimeOptimality.Optimality
