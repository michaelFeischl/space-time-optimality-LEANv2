module

public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauSlabInterpolationWellDefined

/-! Unique source-function right-Radau interpolant on an actual time slab. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- Every continuous vector-valued function on an actual half-open time slab
has exactly one degree-bounded polynomial function matching the selected
right-Radau node values. -/
theorem TimePartition.rightRadauSlabInterpolation_existsUnique
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ContinuousMap (P.slab s) Z) :
    ∃! f : P.rightRadauSlabPolynomial s j Z,
      ∀ i : Fin (j + 2),
        f.val ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ =
          v ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ :=

by exact SpaceTimeOptimality.Optimality.Provider.rightRadauSlabInterpolation_existsUnique

end SpaceTimeOptimality.Optimality

