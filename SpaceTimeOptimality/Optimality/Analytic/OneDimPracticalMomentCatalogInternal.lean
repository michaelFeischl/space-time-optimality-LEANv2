module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPracticalTimePricesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal

/-! Practical moments of a fixed fine solution agree on any physical node
of two independent time forests. They are the genuine half-open L² moments. -/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    {P F Q : TimePartition T} {k : {q : ℕ // 2≤q}} {C C' : Finset (ℝ × ℝ)}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
variable (hC : TimePartition.IsTimeForestCatalog k P F C)
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)

/-- Both the coefficient vector and the true projected local gradient/data
price agree where two independently generated catalogs contain the same node. -/
theorem oneDimPracticalTimeNode_eq_across_catalogs_internal
    (u : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (hD : TimePartition.IsTimeForestCatalog k P Q C') (I : ℝ × ℝ) (hI : I∈C) (hI' : I∈C') :
    oneDimPracticalTimeNodeInternal hC u f hf I=oneDimPracticalTimeNodeInternal hD u f hf I := by
  obtain ⟨_,hab,_,idx,ha,hb⟩ := hC.node_endpoint_bounds_internal I.1 I.2 hI
  apply (oneDimTemporalSearchData_exists_internal P k u f hf hab idx ha hb).unique
  · exact oneDimPracticalTimeNodeInternal_spec hC u f hf I hI idx ha hb
  · exact oneDimPracticalTimeNodeInternal_spec hD u f hf I hI' idx ha hb

/-- Half-open moment equation of the exact coefficient vector selected by
the practical search, for the restriction of the actual global trial u. -/
theorem oneDimPracticalTimeNode_isMomentOn_internal
    (hC : TimePartition.IsTimeForestCatalog k P F C)
    (u : Lp (SpatialH10 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Lp (SpatialL2 n₁ D.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₁ D.openDomain T P f)
    (a b : ℝ) (hI : (a,b)∈C) :
    let hi := hC.node_endpoint_bounds_internal a b hI
    let hloc : volume.restrict (Ioc a b)≤volume.restrict (Ioo 0 T.val) :=
      restrict_Ioo_eq_restrict_Ioc.symm.le.trans (Measure.restrict_mono_set volume (Ioo_subset_Ioo hi.1 hi.2.2.1))
    IsHeatTimeMomentOnInternal a b hi.2.1 k.val (((Lp.memLp u).mono_measure hloc).toLp u)
      (heatTemporalPolynomial_ofCoeffs k.val (oneDimPracticalTimeNodeInternal hC u f hf (a,b)).1) := by
  intro hi hloc
  obtain ⟨i,ha,hb⟩ := hi.2.2.2
  let c := (oneDimPracticalTimeNodeInternal hC u f hf (a,b)).1
  have hmoment := (oneDimPracticalTimeNodeInternal_spec hC u f hf (a,b) hI i ha hb).1
  constructor
  · intro n hn
    rw [heatTemporalPolynomial_ofCoeffs_coeff,dif_neg (by omega)]
  · intro R hR
    let d := fun i : Fin (k.val+1) => R.coeff i
    have he : heatTemporalPolynomial_ofCoeffs k.val d=R := by
      apply PolynomialModule.ext
      ext n
      rw [heatTemporalPolynomial_ofCoeffs_coeff]
      by_cases hn : n<k.val+1
      · simp [hn,d]
      · rw [dif_neg hn,hR n (by omega)]
    rw [← he]
    have tr (m : Measure ℝ) (hm : m=volume.restrict (Ioo a b))
        (hu : MemLp (u : ℝ → V) 2 m)
        (hc : ∀ e : Fin (k.val+1) → V, MemLp (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val e)) 2 m) :
        let ev := fun e : Fin (k.val+1) → V => (hc e).toLp (fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k.val e))
        ⟪hu.toLp u-ev c,ev d⟫_ℝ=0 := by
      subst m
      exact hmoment d
    exact tr _ restrict_Ioo_eq_restrict_Ioc.symm ((Lp.memLp u).mono_measure hloc)
      (fun e => heatPolynomialModule_eval_memLp_Ioc_internal _ a b hi.2.1)

end SpaceTimeOptimality.Optimality
