module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabPolynomial
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- A V-valued polynomial on one actual positive time slab is uniquely
determined by all its values on that slab. -/
theorem oneDimRadauSlabPolynomial_eval_injective_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (i : Fin Q.time.slabCount)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P R : OneDimRadauSlabPolynomial domain rootCount tEnd Q i p k)
    (h : EqOn (fun t : ℝ => PolynomialModule.eval t P.val)
      (fun t : ℝ => PolynomialModule.eval t R.val) (Q.time.slab i)) :
    P = R := by
  apply Subtype.ext
  apply heatPolynomialModule_eq_of_eqOn_Ioo_internal P.val R.val
    (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ)
  intro t ht
  apply h
  exact ⟨ht.1, ht.2.le⟩

end SpaceTimeOptimality.Optimality
