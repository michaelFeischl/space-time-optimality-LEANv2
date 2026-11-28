module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogNodeDataCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Stability of the actual catalog's local temporal price under change of field. -/
public section
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

theorem heatPracticalCatalogNode_localComparison_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (I : {x : ℝ × ℝ // x ∈ C}) :
    ((heatPracticalCatalogNodeDataInternal hC u f hf I).2 : ℝ) ≤
      2 * (∫ t in Ioo I.val.1 I.val.2, ‖u t-v t‖^2) +
      2 * ((heatPracticalCatalogNodeDataInternal hC v f hf I).2 : ℝ) := by
  letI := spatialH10DualRieszInnerInternal n Ω
  letI : CompleteSpace (SpatialH10Dual n Ω) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨h0,hab,ht,idx,ha,hb⟩ := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
  obtain ⟨d,hd,_⟩ := hf.existsUnique_derivative_on_subinterval n Ω T P f idx ha hab hb
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo h0 ht)
  let L := heatSpatialGradientCLM_internal n Ω
  let G := fun z : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) =>
    L.compLp (((Lp.memLp z).mono_measure hμ).toLp z)
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := SpatialVectorL2 n Ω)
    (k.val-1) I.val.1 I.val.2 hab
  have hu := ((heatPracticalCatalogNodeData_eq_iff hC u f hf I _).mp rfl).2 d hd
  have hv := ((heatPracticalCatalogNodeData_eq_iff hC v f hf I _).mp rfl).2 d hd
  let osc := heatSlabDataOscillationInternal (k.val-2) I.val.1 I.val.2 hab d
  change _ = ‖G u-S.starProjection (G u)‖^2+osc at hu
  change _ = ‖G v-S.starProjection (G v)‖^2+osc at hv
  have hdist : ‖G u-S.starProjection (G u)‖ ≤ ‖G u-S.starProjection (G v)‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, S.toSubmodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem (S.starProjection_apply_mem _)
  have ht' : ‖G u-S.starProjection (G u)‖ ≤ ‖G u-G v‖+‖G v-S.starProjection (G v)‖ :=
    hdist.trans (by simpa only [dist_eq_norm] using dist_triangle (G u) (G v) (S.starProjection (G v)))
  have he : ‖G u-G v‖^2 = ∫ t in Ioo I.val.1 I.val.2, ‖u t-v t‖^2 := by
    rw [← heatLoadSlab_norm_sq_integral_internal]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G u) (G v),
      L.coeFn_compLp (((Lp.memLp u).mono_measure hμ).toLp u),
      L.coeFn_compLp (((Lp.memLp v).mono_measure hμ).toLp v),
      ((Lp.memLp u).mono_measure hμ).coeFn_toLp,
      ((Lp.memLp v).mono_measure hμ).coeFn_toLp] with t ht1 ht2 ht3 ht4 ht5
    change (G u-G v) t=G u t-G v t at ht1
    change G u t=L _ at ht2
    change G v t=L _ at ht3
    rw [ht1,ht2,ht3,ht4,ht5,← map_sub]
    change ‖spatialH10GradientLinear n Ω (u t-v t)‖^2 = _
    rw [spatialH10GradientLinear_apply, spatialH10_norm_eq_gradientNorm]
    rfl
  rw [hu,hv,← he]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht' 2
  have hosc : 0 ≤ osc := heatSlabDataOscillationInternal_nonneg ..
  nlinarith only [hsq,hosc,sq_nonneg (‖G u-G v‖-‖G v-S.starProjection (G v)‖)]

end SpaceTimeOptimality.Optimality
