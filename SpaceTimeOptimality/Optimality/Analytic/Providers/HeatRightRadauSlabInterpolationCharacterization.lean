module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolation

/-! Provider proof for the complete source-function right-Radau interpolation rule. -/

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- The chosen actual-slab polynomial function is characterized by all of its
selected right-Radau nodal values. -/
theorem rightRadauInterpolation_iff
    {tEnd : {t : ℝ // 0 < t}} {P : TimePartition tEnd}
    {s : Fin P.slabCount} {j : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {v : ContinuousMap (P.slab s) Z}
    {f : P.rightRadauSlabPolynomial s j Z} :
    f = P.rightRadauInterpolation s j Z v ↔
      ∀ i : Fin (j + 2),
        f.val ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ =
          v ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ := by
  constructor
  · intro h
    subst f
    exact (Classical.choose_spec (P.rightRadauSlabInterpolation_existsUnique s j Z v)).1
  · intro hf
    exact (Classical.choose_spec
      (P.rightRadauSlabInterpolation_existsUnique s j Z v)).2 f hf

end SpaceTimeOptimality.Optimality.Provider
