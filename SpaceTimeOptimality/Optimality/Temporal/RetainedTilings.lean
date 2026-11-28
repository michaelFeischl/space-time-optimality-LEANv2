module

public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
public import Mathlib.Data.Finset.Defs

/-! Literal feasible retained paths: actual full time partitions with the
source one-sided grading and every interval in the supplied catalog. -/

public section
namespace SpaceTimeOptimality.Optimality.TimePartition

/-- Feasible time tilings at one budget, specified using physical endpoints. -/
@[expose] def retainedTilings {tEnd : {t : ℝ // 0 < t}} (catalog : Finset (ℝ × ℝ))
    (Cgrad : {c : ℝ // 1 ≤ c}) : Set (TimePartition tEnd) :=
  {P | P.IsForwardGraded Cgrad ∧
    ∀ i : Fin P.slabCount, (P.cut i.castSucc, P.cut i.succ) ∈ catalog}

end SpaceTimeOptimality.Optimality.TimePartition
