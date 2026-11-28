module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjection
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

@[expose] public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The endpoint-complement projection on an actual time-partition slab. -/
noncomputable def TimePartition.endpointComplementProjection
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (i : Fin P.slabCount) (k : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] :
    Lp Z 2 (volume.restrict (P.slab i)) →L[ℝ]
      Lp Z 2 (volume.restrict (P.slab i)) :=
  heatEndpointComplementProjection Z (P.cut i.castSucc) (P.cut i.succ)
    (P.cut_strictMono i.castSucc_lt_succ) k

end SpaceTimeOptimality.Optimality
