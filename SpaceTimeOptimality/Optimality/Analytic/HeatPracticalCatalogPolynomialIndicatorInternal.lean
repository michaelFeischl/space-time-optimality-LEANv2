module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectFieldProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogCommonTimeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalEstimatorInternal

import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Control of a time-polynomial's physical Radau defect and original load
oscillation on an actual catalog interval. -/
public section
open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Every trial polynomial on a catalog slab has a physical temporal indicator.
The actual local price and its squared distance from the field pay for it. -/
theorem heatPracticalCatalogNode_polynomialIndicator_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f)
    (A : TimePartition T) (i : Fin A.slabCount)
    (hnode : (A.cut i.castSucc,A.cut i.succ) ∈ C)
    (W : PolynomialModule ℝ (SpatialH10 n Ω)) (hW : ∀ m, k.val<m → W.coeff m=0) :
    let j := k.val-2
    let c := Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1))
    let data := heatPracticalCatalogNodeDataInternal hC v f hf ⟨_,hnode⟩
    ∃ η : NNReal, IsHeatPhysicalTemporalIndicatorSqInternal n Ω A j i W f η ∧
      (η : ℝ) ≤ (1+2*c^2) * ((∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
        ‖PolynomialModule.eval t W-v t‖^2) + (data.2 : ℝ)) := by
  intro j c data
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  let a := A.cut i.castSucc
  let b := A.cut i.succ
  have hab : a<b := A.cut_strictMono i.castSucc_lt_succ
  obtain ⟨ha,_,hb,parent,hleft,hright⟩ := hC.node_endpoint_bounds_internal a b hnode
  obtain ⟨g,hg,_⟩ := hf.existsUnique_derivative_on_subinterval n Ω T P f parent hleft hab hright
  let osc := heatSlabDataOscillationInternal j a b hab g
  have hosc : 0 ≤ osc := heatSlabDataOscillationInternal_nonneg ..
  let defect := heatPhysicalGradientDefectInternal n Ω A j i W
  refine ⟨⟨‖defect‖^2 + osc,add_nonneg (sq_nonneg _) hosc⟩,⟨g,hg,rfl⟩,?_⟩
  let hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)
  let vin := ((Lp.memLp v).mono_measure hμ).toLp v
  let L := heatSpatialGradientCLM_internal n Ω
  let grad := L.compLp vin
  let Z := PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) W
  let wz := (heatTemporalPolynomial_eval_memLp_internal Z a b).toLp _
  let low := heatHilbertSlabPolynomialProjection_internal (j+1) a b hab grad
  have hk : j+2 = k.val := Nat.sub_add_cancel k.property
  have hZ m (hm : j+2 < m) : Z.coeff m = 0 := by
    change spatialH10GradientLinear n Ω (W.coeff m)=0
    rw [hW m (hk ▸ hm),map_zero]
  have hnorm := A.radauDefect_le_field_projection_residual_internal i j Z hZ grad
  change ‖defect‖ ≤ c*(‖wz-grad‖+‖grad-low‖) at hnorm
  have hp := ((heatPracticalCatalogNodeData_eq_iff hC v f hf ⟨_,hnode⟩ _).mp rfl).2 g hg
  have hdeg : k.val-1 = j+1 := by omega
  simp only [hdeg] at hp
  change (data.2 : ℝ) = ‖grad-low‖^2 + osc at hp
  have hd : ‖wz-grad‖^2 = ∫ t in Ioo a b, ‖PolynomialModule.eval t W-v t‖^2 := by
    rw [← heatLoadSlab_norm_sq_integral_internal]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub wz grad,(heatTemporalPolynomial_eval_memLp_internal Z a b).coeFn_toLp,
      L.coeFn_compLp vin,((Lp.memLp v).mono_measure hμ).coeFn_toLp] with t hs hw hgr hv
    change (wz-grad) t = wz t-grad t at hs
    change wz t = PolynomialModule.eval t Z at hw
    change grad t = L (vin t) at hgr
    rw [hs,hw,hgr,hv]
    change ‖PolynomialModule.eval t (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) W) -
      spatialH10GradientLinear n Ω (v t)‖^2 = _
    rw [show PolynomialModule.eval t (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) W) =
      spatialH10GradientLinear n Ω (PolynomialModule.eval t W) from
        PolynomialModule.eval_map ℝ (spatialH10GradientLinear n Ω) W t,← map_sub,spatialH10GradientLinear_apply,spatialH10_norm_eq_gradientNorm]
    rfl
  change ‖defect‖^2+osc ≤ (1+2*c^2)*((∫ t in Ioo a b, ‖PolynomialModule.eval t W-v t‖^2)+(data.2 : ℝ))
  rw [← hd,hp]
  have pair : (‖wz-grad‖+‖grad-low‖)^2 ≤ 2*(‖wz-grad‖^2+‖grad-low‖^2) := by
    nlinarith only [sq_nonneg (‖wz-grad‖-‖grad-low‖)]
  have sq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at sq
  have h := sq.trans (mul_le_mul_of_nonneg_left pair (sq_nonneg c))
  nlinarith only [h,sq_nonneg ‖wz-grad‖,sq_nonneg ‖grad-low‖,mul_nonneg (sq_nonneg c) hosc]

end SpaceTimeOptimality.Optimality
