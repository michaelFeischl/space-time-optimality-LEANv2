module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalMomentCatalogInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentEndpointPairInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! Stability of both endpoint traces of the practical catalog moments
in terms of the actual fields on each physical interval. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F : TimePartition T} {k : {q : ℕ // 2≤q}} {C : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Inserting the moments of the comparison solution at a left or right
physical node costs at most (k+1)² times the actual local L²(V) discrepancy. -/
theorem oneDimPracticalTimeMoment_endpointDifference_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C) (u v : Lp V 2 μT)
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT) (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)
    (a b : ℝ) (hI : (a,b)∈C) :
    let p := fun w => heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC w f hf (a,b)).1
    ∀ x∈({a,b} : Set ℝ), (b-a)*‖PolynomialModule.eval x (p u)-PolynomialModule.eval x (p v)‖^2≤
      ((k.val:ℝ)+1)^2*(∫ t in Ioo a b, ‖u t-v t‖^2) := by
  intro p x hx
  obtain ⟨ha,hab,hb,_⟩ := hC.node_endpoint_bounds_internal a b hI
  have hloc : volume.restrict (Ioc a b)≤μT := restrict_Ioo_eq_restrict_Ioc.symm.le.trans (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))
  let r := fun w : Lp V 2 μT => ((Lp.memLp w).mono_measure hloc).toLp w
  have hu : IsHeatTimeMomentOnInternal a b hab k.val (r u) (p u) := oneDimPracticalTimeNode_isMomentOn_internal hC u f hf a b hI
  have hv : IsHeatTimeMomentOnInternal a b hab k.val (r v) (p v) := oneDimPracticalTimeNode_isMomentOn_internal hC v f hf a b hI
  apply (heatTimeMomentOn_endpoint_pair_internal hu hv x hx).trans_eq
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (r u) (r v),((Lp.memLp u).mono_measure hloc).coeFn_toLp,
    ((Lp.memLp v).mono_measure hloc).coeFn_toLp] with t he hu' hv'
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : V => ‖z‖^2) (he.trans (congrArg₂ (·-·) hu' hv'))

end SpaceTimeOptimality.Optimality
