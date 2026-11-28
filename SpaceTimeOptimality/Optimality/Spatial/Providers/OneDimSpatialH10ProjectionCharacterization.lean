module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialH10Projection

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.Provider

/-- Complete FE membership and exact L²-value characterization of the
chosen conforming H₀¹ lift. -/
theorem oneDimSpatialH10Projection_iff
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {p : {q : ℕ // 1 ≤ q}}
    {M : OneDimForestMesh domain rootCount}
    {u w : SpatialH10 ⟨1, by decide⟩ domain.openDomain} :
    (w ∈ oneDimConformingFESpace domain rootCount p M ∧
      w.value.val =
        oneDimSpatialL2Projection domain rootCount p M u.value.val) ↔
      w = oneDimSpatialH10Projection domain rootCount p M u := by
  let h := oneDimSpatialH10Projection_wellDefined domain rootCount p M u
  have hc := Classical.choose_spec h
  constructor
  · intro hw
    exact hc.2 w hw
  · intro hw
    subst w
    exact hc.1

end SpaceTimeOptimality.Optimality.Provider
