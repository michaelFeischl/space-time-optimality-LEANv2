module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPracticalCatalogNodeDataCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentEndpointPairInternal

/-! Exact catalog moments and endpoint stability for the actual Hilbert-valued field. -/
public section
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

 theorem heatPracticalCatalogNode_isMomentOn_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (I : {x : ℝ × ℝ // x ∈ C}) :
    let hi := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
    let hloc : volume.restrict (Ioc I.val.1 I.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
      restrict_Ioo_eq_restrict_Ioc.symm.le.trans
        (Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1))
    IsHeatTimeMomentOnInternal I.val.1 I.val.2 hi.2.1 k.val
      (((Lp.memLp u).mono_measure hloc).toLp u)
      (heatTemporalPolynomial_ofCoeffs k.val
        (heatPracticalCatalogNodeDataInternal hC u f hf I).1) := by
  intro hi hloc
  let c := (heatPracticalCatalogNodeDataInternal hC u f hf I).1
  have hmoment := ((heatPracticalCatalogNodeData_eq_iff hC u f hf I _).mp rfl).1
  constructor
  · intro m hm
    rw [heatTemporalPolynomial_ofCoeffs_coeff, dif_neg (by omega)]
  · intro R hR
    let d := fun i : Fin (k.val+1) => R.coeff i
    have he : heatTemporalPolynomial_ofCoeffs k.val d = R := by
      apply PolynomialModule.ext
      ext m
      rw [heatTemporalPolynomial_ofCoeffs_coeff]
      by_cases hm : m < k.val+1
      · simp [hm,d]
      · rw [dif_neg hm, hR m (by omega)]
    rw [← he]
    have tr (m : Measure ℝ) (hm : m = volume.restrict (Ioo I.val.1 I.val.2))
        (hu : MemLp (u : ℝ → SpatialH10 n Ω) 2 m)
        (hc : ∀ e : Fin (k.val+1) → SpatialH10 n Ω,
          MemLp (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val e)) 2 m) :
        let ev := fun e : Fin (k.val+1) → SpatialH10 n Ω =>
          (hc e).toLp (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val e))
        ⟪hu.toLp u-ev c,ev d⟫_ℝ = 0 := by
      subst m
      exact hmoment d
    exact tr _ restrict_Ioo_eq_restrict_Ioc.symm ((Lp.memLp u).mono_measure hloc)
      (fun e => heatPolynomialModule_eval_memLp_Ioc_internal _ I.val.1 I.val.2 hi.2.1)

 theorem heatPracticalCatalogNode_endpointDifference_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {P F : TimePartition T}
    {k : {q : ℕ // 2 ≤ q}} {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n Ω T P f) (I : {x : ℝ × ℝ // x ∈ C}) :
    let B := fun w => heatTemporalPolynomial_ofCoeffs k.val
      (heatPracticalCatalogNodeDataInternal hC w f hf I).1
    ∀ t ∈ ({I.val.1, I.val.2} : Set ℝ),
      (I.val.2-I.val.1) * ‖PolynomialModule.eval t (B u)-PolynomialModule.eval t (B v)‖^2 ≤
        ((k.val : ℝ)+1)^2 * (∫ s in Ioo I.val.1 I.val.2, ‖u s-v s‖^2) := by
  intro B t ht
  let hi := hC.node_endpoint_bounds_internal I.val.1 I.val.2 I.property
  have hloc : volume.restrict (Ioc I.val.1 I.val.2) ≤ volume.restrict (Ioo 0 T.val) :=
    restrict_Ioo_eq_restrict_Ioc.symm.le.trans
      (Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1))
  let r := fun w : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) =>
    ((Lp.memLp w).mono_measure hloc).toLp w
  have hu : IsHeatTimeMomentOnInternal I.val.1 I.val.2 hi.2.1 k.val (r u) (B u) :=
    heatPracticalCatalogNode_isMomentOn_internal hC u f hf I
  have hv : IsHeatTimeMomentOnInternal I.val.1 I.val.2 hi.2.1 k.val (r v) (B v) :=
    heatPracticalCatalogNode_isMomentOn_internal hC v f hf I
  apply (heatTimeMomentOn_endpoint_pair_internal hu hv t ht).trans_eq
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (r u) (r v), ((Lp.memLp u).mono_measure hloc).coeFn_toLp,
    ((Lp.memLp v).mono_measure hloc).coeFn_toLp] with s he hu' hv'
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : SpatialH10 n Ω => ‖z‖^2)
    (he.trans (congrArg₂ (·-·) hu' hv'))

end SpaceTimeOptimality.Optimality
