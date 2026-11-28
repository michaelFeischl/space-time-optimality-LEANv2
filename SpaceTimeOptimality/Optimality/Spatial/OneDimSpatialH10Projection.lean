module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10ProjectionWellDefined

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The unique conforming H₀¹ member whose stored value is the exact spatial
L² projection of the input's stored value. -/
@[expose] noncomputable def oneDimSpatialH10Projection
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, by decide⟩ domain.openDomain) :
    SpatialH10 ⟨1, by decide⟩ domain.openDomain :=
  Classical.choose (oneDimSpatialH10Projection_wellDefined
    domain rootCount p M u)

end SpaceTimeOptimality.Optimality
