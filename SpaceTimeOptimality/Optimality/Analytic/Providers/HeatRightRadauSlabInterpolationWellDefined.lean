module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabPolynomialFunctionRestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualSlabInterpolationInternal

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- The source's actual-slab interpolation equations uniquely determine a
degree-bounded polynomial function on that slab. -/
theorem rightRadauSlabInterpolation_existsUnique
    {tEnd : {t : ℝ // 0 < t}} {P : TimePartition tEnd}
    {s : Fin P.slabCount} {j : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {v : ContinuousMap (P.slab s) Z} :
    ∃! f : P.rightRadauSlabPolynomial s j Z,
      ∀ i : Fin (j + 2),
        f.val ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ =
          v ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ := by
  obtain ⟨q, hq, hu⟩ := P.rightRadauInterpolation_existsUnique_internal s j Z v
  refine ⟨P.rightRadauSlabRestrict s j Z q, ?_, ?_⟩
  · exact hq
  · intro f hf
    obtain ⟨q', hrepr⟩ := f.property
    have hq' : ∀ i : Fin (j + 2),
        PolynomialModule.eval (P.rightRadauNode s j i) q'.val =
          v ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩ := by
      intro i
      rw [← hrepr ⟨P.rightRadauNode s j i, P.rightRadauNode_mem_slab s j i⟩]
      exact hf i
    have heq : q' = q := hu q' hq'
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rw [hrepr t, heq]
    rfl

end SpaceTimeOptimality.Optimality.Provider
