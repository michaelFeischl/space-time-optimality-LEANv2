module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCountRefinementInternal
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Algebra.Order.Floor.Ring

/-! The comparison infimum from Theorem 3.1 with the physical interval
solver, its measured estimator, and the full admissible competitor family. -/

@[expose] public section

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

/-- The infimum in the displayed instance comparison over all generated
admissible interval meshes satisfying the scaled physical prism budget. -/
noncomputable def oneDimRadauComparisonInfInternal (C : ℝ≥0) (N : ℕ) : ℝ≥0∞ :=
  ⨅ q : {Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀ //
      (C : ℝ) * (Q.val.prismCount : ℝ) ≤ N},
    ENNReal.ofReal (oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL
      Q₀ hQ₀ q.val load u₀ hload)

/-- For a positive comparison constant the scaled test is exactly the
integer budget in σ(⌊N/C⌋), including budgets below one. -/
theorem oneDimRadauComparisonInfInternal_floor (C : ℝ≥0) (hC : 0 < C) (N : ℕ) :
    oneDimRadauComparisonInfInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ load u₀ hload C N =
    ⨅ q : {Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀ //
        Q.val.prismCount ≤ ⌊(N : ℝ) / (C : ℝ)⌋₊},
      ENNReal.ofReal (oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL
        Q₀ hQ₀ q.val load u₀ hload) := by
  have hpos : 0 < (C : ℝ) := hC
  have equiv (x : ℕ) : (C : ℝ) * (x : ℝ) ≤ N ↔ x ≤ ⌊(N : ℝ) / (C : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) hpos.le), le_div_iff₀ hpos, mul_comm]
  apply le_antisymm
  · refine le_iInf fun q => ?_
    unfold oneDimRadauComparisonInfInternal
    apply iInf_le_of_le ⟨q.val, (equiv _).mpr q.property⟩
    exact le_rfl
  · refine le_iInf fun q => ?_
    apply iInf_le_of_le ⟨q.val, (equiv _).mp q.property⟩
    exact le_rfl

/-- All budgets strictly below the scaled initial prism count have
extended comparison infimum +∞, even if the spatial competitors are ungraded. -/
theorem oneDimRadauComparisonInfInternal_empty (C : ℝ≥0) (N : ℕ)
    (hN : (N : ℝ) < (C : ℝ) * Q₀.prismCount) :
    oneDimRadauComparisonInfInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ load u₀ hload C N = ⊤ := by
  letI : IsEmpty {Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀ //
      (C : ℝ) * (Q.val.prismCount : ℝ) ≤ N} := ⟨fun q => by
    have hcount : (Q₀.prismCount : ℝ) ≤ q.val.val.prismCount := by
      exact_mod_cast OneDimSpaceTimeMesh.prismCount_le_of_reachable q.val.property.1
    exact (not_le_of_gt (hN.trans_le (mul_le_mul_of_nonneg_left hcount C.property))) q.property⟩
  simp [oneDimRadauComparisonInfInternal]

/-- At the initial level the full comparison inequality of Theorem 3.1
holds for every C > 1, uniformly for all model data. -/
theorem oneDimRadauInstanceComparison_initial_internal (C : ℝ≥0) (hC : 1 < C) :
    let init : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀ :=
      ⟨Q₀, Relation.ReflTransGen.refl, hQ₀⟩
    ENNReal.ofReal (oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL
      Q₀ hQ₀ init load u₀ hload) ≤
      (C : ℝ≥0∞) * oneDimRadauComparisonInfInternal domain rootCount tEnd p k Cgrad CrCFL
        Q₀ hQ₀ load u₀ hload C Q₀.prismCount := by
  intro init
  have hpos : (0 : ℝ) < Q₀.prismCount := by exact_mod_cast Q₀.prismCount_pos
  have hCreal : (1 : ℝ) < (C : ℝ) := hC
  have hN := lt_mul_of_one_lt_left hpos hCreal
  rw [oneDimRadauComparisonInfInternal_empty domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀
    load u₀ hload C _ hN, ENNReal.mul_top (by exact_mod_cast (zero_lt_one.trans hC).ne')]
  exact le_top

end SpaceTimeOptimality.Optimality
