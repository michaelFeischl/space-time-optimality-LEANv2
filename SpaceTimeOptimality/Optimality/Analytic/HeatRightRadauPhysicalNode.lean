module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleCharacterization
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The canonical `j+2` right-Radau nodes on the actual slab `(a,b]`. -/
noncomputable def TimePartition.rightRadauNode
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) : Fin (j + 2) → ℝ :=
  fun i => P.cut s.castSucc +
    (P.cut s.succ - P.cut s.castSucc) *
      ((Fin.snoc (heatRightRadauUnitRule_internal j).1 1 :
        Fin (j + 2) → ℝ) i)

end SpaceTimeOptimality.Optimality
