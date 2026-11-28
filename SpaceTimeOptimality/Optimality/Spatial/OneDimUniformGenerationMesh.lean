module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFullGenerationTree
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMesh

public section

namespace SpaceTimeOptimality.Optimality

/-- The mesh that uniformly bisects each root exactly `g` times. -/
@[expose] def oneDimUniformGenerationMesh
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (g : ℕ) :
    OneDimForestMesh domain rootCount :=
  ⟨fun _ => oneDimFullGenerationTree g⟩

end SpaceTimeOptimality.Optimality
