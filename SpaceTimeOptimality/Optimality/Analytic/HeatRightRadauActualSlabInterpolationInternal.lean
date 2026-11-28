module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInterpolationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal

/-! Unique auxiliary polynomial interpolation at the selected nodes of an actual time slab. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Every continuous vector-valued input on an actual half-open slab has a
unique degree-`≤j+1` polynomial representative matching its values at all
`j+2` selected physical right-Radau nodes. This auxiliary result does not yet
identify the source operator's restricted-function codomain. -/
theorem TimePartition.rightRadauInterpolation_existsUnique_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (v : ContinuousMap (P.slab s) Z) :
    ∃! q : {q : PolynomialModule ℝ Z //
        ∀ m : ℕ, j + 1 < m → q.coeff m = 0},
      ∀ i : Fin (j + 2),
        PolynomialModule.eval (P.rightRadauNode s j i) q.val =
          v ⟨P.rightRadauNode s j i,
            P.rightRadauNode_mem_slab s j i⟩ := by
  exact heatPolynomialModule_fin_nodes_existsUnique_internal
    (P.rightRadauNode s j) (P.rightRadauNode_injective s j)
    (fun i => v ⟨P.rightRadauNode s j i,
      P.rightRadauNode_mem_slab s j i⟩)

end SpaceTimeOptimality.Optimality
