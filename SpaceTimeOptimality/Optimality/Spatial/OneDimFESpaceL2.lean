module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The value image of the one-dimensional conforming FE space in spatial `L²`. -/
@[expose] noncomputable def oneDimConformingFESpaceL2
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q})
    (M : OneDimForestMesh domain rootCount) :
    Set (SpatialL2 ⟨1, by decide⟩ domain.openDomain) :=
  (fun u : SpatialH10 ⟨1, by decide⟩ domain.openDomain => u.value.val) ''
    oneDimConformingFESpace domain rootCount p M

end SpaceTimeOptimality.Optimality
