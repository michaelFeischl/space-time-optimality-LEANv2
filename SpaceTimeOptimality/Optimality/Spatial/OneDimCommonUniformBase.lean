module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefines
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimCommonUniformBase

public section

namespace SpaceTimeOptimality.Optimality

/-- One uniform midpoint generation refines every initial-slab spatial mesh. -/
theorem OneDimSpaceTimeMesh.exists_commonUniformGeneration
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (Q0 : OneDimSpaceTimeMesh domain rootCount tEnd) :
    ∃ gStar : ℕ, ∀ i : Fin Q0.time.slabCount,
      (Q0.spatial i).Refines
        (oneDimUniformGenerationMesh domain rootCount gStar) :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimCommonUniformBase

end SpaceTimeOptimality.Optimality

