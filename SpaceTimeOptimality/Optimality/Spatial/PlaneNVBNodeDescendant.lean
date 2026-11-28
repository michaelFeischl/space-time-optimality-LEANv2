module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNodeSelectedChild

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace TwoDimNVBTriangle

/-- Evaluate a finite child-choice word from a tagged triangle. -/
noncomputable def descendant (t : TwoDimNVBTriangle) (path : List Bool) :
    TwoDimNVBTriangle :=
  path.foldl selectedChild t

end TwoDimNVBTriangle
end SpaceTimeOptimality.Optimality
