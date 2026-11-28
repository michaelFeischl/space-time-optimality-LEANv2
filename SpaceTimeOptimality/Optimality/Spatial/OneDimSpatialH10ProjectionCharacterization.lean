module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10Projection
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimSpatialH10ProjectionCharacterization

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The H₀¹ projector is exactly the unique conforming FE member whose stored
L² value is the orthogonal projection of the input value. -/
theorem oneDimSpatialH10Projection_iff
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount)
    (u w : SpatialH10 ⟨1, by decide⟩ domain.openDomain) :
    (w ∈ oneDimConformingFESpace domain rootCount p M ∧
      w.value.val =
        oneDimSpatialL2Projection domain rootCount p M u.value.val) ↔
      w = oneDimSpatialH10Projection domain rootCount p M u :=

by exact SpaceTimeOptimality.Optimality.Provider.oneDimSpatialH10Projection_iff

end SpaceTimeOptimality.Optimality

