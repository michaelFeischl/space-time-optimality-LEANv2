module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10ProjectionLiftExistsUnique

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

theorem oneDimSpatialH10Projection_wellDefined
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {p : {q : ℕ // 1 ≤ q}}
    {M : OneDimForestMesh domain rootCount}
    {u : SpatialH10 ⟨1, by decide⟩ domain.openDomain} :
    ∃! w : SpatialH10 ⟨1, by decide⟩ domain.openDomain,
      w ∈ oneDimConformingFESpace domain rootCount p M ∧
        w.value.val =
          oneDimSpatialL2Projection domain rootCount p M u.value.val := by
  exact oneDimSpatialH10Projection_existsUnique domain rootCount p M u

end SpaceTimeOptimality.Optimality.Provider
