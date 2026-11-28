module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2ProjectionWellDefined

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The spatial L² orthogonal projection onto the conforming degree-p FE
space of an actual one-dimensional forest mesh, chosen by its unique
source pairing characterization. -/
@[expose] noncomputable def oneDimSpatialL2Projection
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain :=
  Classical.choose (oneDimSpatialL2Projection_existsUnique domain rootCount p M f)

end SpaceTimeOptimality.Optimality
