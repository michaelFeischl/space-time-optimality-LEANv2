module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalMomentCatalogInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFineLocalTimePriceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Compare the genuine practical local time prices of different fields,
with the same load derivative and unrestricted physical time slab. -/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F : TimePartition T} {k : {q : ℕ // 2≤q}} {C : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "Z" => SpatialVectorL2 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The squared degree-(k−1) projection defect changes by at most twice
the energy of the local field difference plus twice the old squared
defect. The load oscillation is computed from the same initial-slab
derivative for both scores. -/
theorem oneDimPracticalTimeNode_localComparison_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C) (u v : Lp V 2 μT)
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)
    (a b : ℝ) (hI : (a,b)∈C) :
    ((oneDimPracticalTimeNodeInternal hC u f hf (a,b)).2:ℝ) ≤
      2*(∫ t in Ioo a b, ‖u t-v t‖^2)+2*((oneDimPracticalTimeNodeInternal hC v f hf (a,b)).2:ℝ) := by
  letI := spatialH10DualRieszInnerInternal n₁ D.openDomain
  letI : CompleteSpace (SpatialH10Dual n₁ D.openDomain) := by unfold SpatialH10Dual; infer_instance
  obtain ⟨h0,hab,ht,idx,ha,hb⟩ := hC.node_endpoint_bounds_internal a b hI
  obtain ⟨d,hd,_⟩ := hf.existsUnique_derivative_on_subinterval n₁ D.openDomain T P f idx ha hab hb
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo h0 ht)
  let L := oneDimGradientCLM_internal D
  let G := fun z : Lp V 2 μT => L.compLp (((Lp.memLp z).mono_measure hμ).toLp z)
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=Z) (k.val-1) a b hab
  have hu := (oneDimPracticalTimeNodeInternal_spec hC u f hf (a,b) hI idx ha hb).2 d hd
  have hv := (oneDimPracticalTimeNodeInternal_spec hC v f hf (a,b) hI idx ha hb).2 d hd
  let osc := heatSlabDataOscillationInternal (k.val-2) a b hab d
  change _=‖G u-S.starProjection (G u)‖^2+osc at hu
  change _=‖G v-S.starProjection (G v)‖^2+osc at hv
  have hdist : ‖G u-S.starProjection (G u)‖≤‖G u-S.starProjection (G v)‖ := by
    rw [← dist_eq_norm,← dist_eq_norm,S.toSubmodule.dist_starProjection_eq_infDist]
    exact Metric.infDist_le_dist_of_mem (S.starProjection_apply_mem _)
  have ht' : ‖G u-S.starProjection (G u)‖≤‖G u-G v‖+‖G v-S.starProjection (G v)‖ :=
    hdist.trans (by simpa only [dist_eq_norm] using dist_triangle (G u) (G v) (S.starProjection (G v)))
  have he : ‖G u-G v‖^2=∫ t in Ioo a b, ‖u t-v t‖^2 := by
    rw [← heatLoadSlab_norm_sq_integral_internal]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (G u) (G v),L.coeFn_compLp (((Lp.memLp u).mono_measure hμ).toLp u),
      L.coeFn_compLp (((Lp.memLp v).mono_measure hμ).toLp v),((Lp.memLp u).mono_measure hμ).coeFn_toLp,
      ((Lp.memLp v).mono_measure hμ).coeFn_toLp] with t ht1 ht2 ht3 ht4 ht5
    change (G u-G v) t=G u t-G v t at ht1
    change G u t=L _ at ht2
    change G v t=L _ at ht3
    rw [ht1,ht2,ht3,ht4,ht5,← map_sub]
    exact congrArg (·^2) ((congrArg norm (oneDimGradientCLM_internal_apply D (u t-v t))).trans
      (spatialH10_norm_eq_gradientNorm n₁ D.openDomain (u t-v t)).symm)
  rw [hu,hv,← he]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht' 2
  have hosc : 0≤osc := heatSlabDataOscillationInternal_nonneg ..
  nlinarith only [hsq,hosc,sq_nonneg (‖G u-G v‖-‖G v-S.starProjection (G v)‖)]

end SpaceTimeOptimality.Optimality
