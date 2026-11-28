module

public import SpaceTimeOptimality.Optimality.Spatial.HDTaggedSimplexSelectedChild

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace HDTaggedSimplex

/-- Evaluate a finite ordered Stevenson child-choice word from a tagged simplex. -/
noncomputable def descendant {n : ℕ} (s : HDTaggedSimplex n)
    (path : List Bool) : HDTaggedSimplex n :=
  path.foldl selectedChild s

end HDTaggedSimplex
end SpaceTimeOptimality.Optimality
