module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimRadauComparisonInternal

/-! The actual interval comparison infimum has the exact finite-budget
threshold determined by the initial prism count. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load)

/-- Each affordable actual comparison mesh bounds the infimum from above. -/
theorem oneDimRadauComparisonInfInternal_le_of_affordable (C : ℝ≥0) (N : ℕ)
    (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
    (hQ : (C : ℝ) * (Q.val.prismCount : ℝ) ≤ N) :
    oneDimRadauComparisonInfInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ load u₀ hload C N ≤
    ENNReal.ofReal (oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL
      Q₀ hQ₀ Q load u₀ hload) := by
  unfold oneDimRadauComparisonInfInternal
  apply iInf_le_of_le ⟨Q,hQ⟩
  exact le_rfl

/-- The comparison infimum is finite exactly when the initial physical
mesh fits the budget. Equality at the threshold is included. -/
theorem oneDimRadauComparisonInfInternal_lt_top_iff (C : ℝ≥0) (N : ℕ) :
    oneDimRadauComparisonInfInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ load u₀ hload C N < ⊤ ↔
      (C : ℝ) * (Q₀.prismCount : ℝ) ≤ N := by
  constructor
  · intro h
    by_contra! hN
    rw [oneDimRadauComparisonInfInternal_empty domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀
      load u₀ hload C N hN] at h
    exact h.false
  · intro hN
    let init : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀ :=
      ⟨Q₀, Relation.ReflTransGen.refl, hQ₀⟩
    exact (oneDimRadauComparisonInfInternal_le_of_affordable domain rootCount tEnd p k Cgrad CrCFL
      Q₀ hQ₀ load u₀ hload C N init hN).trans_lt ENNReal.ofReal_lt_top

/-- The comparison inequality at any mesh of zero measured estimator,
also when the set of competitors at the accepted size is nonempty. -/
theorem oneDimRadauInstanceComparison_of_zero_internal
    (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀) (C : ℝ≥0)
    (hz : oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL
      Q₀ hQ₀ Q load u₀ hload = 0) :
    ENNReal.ofReal (oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL
      Q₀ hQ₀ Q load u₀ hload) ≤ (C : ℝ≥0∞) *
      oneDimRadauComparisonInfInternal domain rootCount tEnd p k Cgrad CrCFL
        Q₀ hQ₀ load u₀ hload C Q.val.prismCount := by
  simp [hz]

end SpaceTimeOptimality.Optimality
