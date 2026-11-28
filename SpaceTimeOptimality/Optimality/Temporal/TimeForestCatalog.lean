module

public import SpaceTimeOptimality.Optimality.Temporal.TimeSlabEndpointPairs
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep

/-! Literal refinement/catalog source owner: TimeForestCatalog. -/

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- The physical nodes created along a finite sequence of actual equal
sections, retaining the initial intervals and every split parent. -/
inductive IsTimeForestCatalog {tEnd : {t : ℝ // 0 < t}}
    (k : {d : ℕ // 2 ≤ d}) (P₀ : TimePartition tEnd) :
    TimePartition tEnd → Finset (ℝ × ℝ) → Prop where
  | initial : IsTimeForestCatalog k P₀ P₀ P₀.slabEndpointPairs
  | step {P Q C} : IsTimeForestCatalog k P₀ P C → P.IsEqualMSectionStep Q k →
      IsTimeForestCatalog k P₀ Q (C ∪ Q.slabEndpointPairs)

end SpaceTimeOptimality.Optimality.TimePartition
