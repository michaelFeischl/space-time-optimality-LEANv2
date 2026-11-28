module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabPolynomialFunction
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal

/-! Auxiliary restriction of degree-bounded vector polynomials to actual right-Radau slabs. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Restrict a degree-`≤j+1` vector polynomial to the actual half-open slab,
returning the source's function-on-slab carrier. -/
def TimePartition.rightRadauSlabRestrict
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : {q : PolynomialModule ℝ Z //
        ∀ m : ℕ, j + 1 < m → q.coeff m = 0}) :
    P.rightRadauSlabPolynomial s j Z :=
  ⟨⟨fun t => PolynomialModule.eval t.val q.val,
      (heatTemporalPolynomial_eval_continuous_internal q.val).comp continuous_subtype_val⟩,
    ⟨q, fun _ => rfl⟩⟩

/-- A polynomial is determined by its restriction to a positive actual slab. -/
theorem TimePartition.rightRadauSlabRestrict_injective
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    Function.Injective (P.rightRadauSlabRestrict s j Z) := by
  intro q r h
  apply Subtype.ext
  apply heatPolynomialModule_eq_of_eqOn_Ioo_internal q.val r.val
    (P.cut s.castSucc) (P.cut s.succ)
    (P.cut_strictMono s.castSucc_lt_succ)
  intro t ht
  have hmem : t ∈ P.slab s := ⟨ht.1, ht.2.le⟩
  have hval := congrArg
    (fun F : P.rightRadauSlabPolynomial s j Z => F.val ⟨t, hmem⟩) h
  change PolynomialModule.eval t q.val = PolynomialModule.eval t r.val at hval
  exact hval

end SpaceTimeOptimality.Optimality
