module

public import SpaceTimeOptimality.Optimality.Analytic.Providers.HeatRightRadauSlabInterpolationCharacterization

/-! Complete all-candidate characterization of right-Radau slab interpolation. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- A degree-bounded slab function is the chosen interpolant exactly when it
matches the input at every selected physical right-Radau node. -/
theorem TimePartition.rightRadauInterpolation_iff
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ContinuousMap (P.slab s) Z) (f : P.rightRadauSlabPolynomial s j Z) :
    f = P.rightRadauInterpolation s j Z v ↔
      ∀ i : Fin (j + 2),
        f.val ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ =
          v ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ :=

by exact SpaceTimeOptimality.Optimality.Provider.rightRadauInterpolation_iff

end SpaceTimeOptimality.Optimality

