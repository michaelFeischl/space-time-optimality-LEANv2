module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjectionIff

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- Full characterization of the endpoint-complement projection on an actual slab. -/
theorem timePartitionEndpointComplementProjectionEqIff
    {tEnd : {t : ℝ // 0 < t}} {P : TimePartition tEnd}
    {i : Fin P.slabCount} {k : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {g e : Lp Z 2 (volume.restrict (P.slab i))} :
    e = P.endpointComplementProjection i k Z g ↔
      (∀ q : PolynomialModule ℝ Z,
        (∀ m : ℕ, k < m → q.coeff m = 0) →
        PolynomialModule.eval (P.cut i.succ) q = 0 →
        ⟪e, heatPolynomialModule_evalLp_Ioc_internal
          (P.cut i.castSucc) (P.cut i.succ)
          (P.cut_strictMono i.castSucc_lt_succ) q⟫_ℝ = 0) ∧
      g - e ∈ ((heatEndpointZeroTemporalPolynomialSubmodule Z
        (P.cut i.castSucc) (P.cut i.succ)
        (P.cut_strictMono i.castSucc_lt_succ) k)ᗮ)ᗮ := by
  exact heatEndpointComplementProjection_eq_iff Z
    (P.cut i.castSucc) (P.cut i.succ)
    (P.cut_strictMono i.castSucc_lt_succ) k g e

end SpaceTimeOptimality.Optimality.Provider
