module

public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import Mathlib.Data.Finset.Defs

public section

namespace SpaceTimeOptimality.Optimality

/-- Every chosen original slab is replaced by all of its equal children
and every other original slab remains a slab of the output partition. -/
@[expose] def TimePartition.IsMarkedSectionPartition {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (k : {d : ℕ // 2 ≤ d})
    (S : Finset (Fin P.slabCount)) (T : TimePartition tEnd) : Prop :=
  (∀ i ∈ S, ∀ j : Fin (temporalSubdivisionCount k), ∃ q, T.slab q = P.equalChildSlab i k j) ∧
    (∀ i ∉ S, ∃ q, T.slab q = P.slab i)

end SpaceTimeOptimality.Optimality
