module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauTwoNodeInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

/-!
# The constructive two-node Radau rule on a time-partition slab
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The two-node right-Radau rule on the actual positive slab `(t_i,t_{i+1}]`.
Its interval integral is over `t_i..t_{i+1}`, which agrees with the source's
half-open slab for Lebesgue integration. -/
noncomputable def TimePartition.rightRadauTwoNode_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (i : Fin P.slabCount) :
    HeatRightRadauRuleInternal 2 (by omega)
      (P.cut i.castSucc) (P.cut i.succ)
      (P.cut_strictMono i.castSucc_lt_succ) :=
  heatRightRadauTwoNode_internal _ _ (P.cut_strictMono i.castSucc_lt_succ)

end SpaceTimeOptimality.Optimality
