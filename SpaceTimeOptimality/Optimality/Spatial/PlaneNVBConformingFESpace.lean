module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwiseDegreeLE
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CellsAnchor

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The conforming degree-`p` finite element space on the physical leaf triangles
of a planar newest-vertex bisection mesh. -/
def planeNVBConformingFESpace
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (p : {q : ℕ // 1 ≤ q}) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    Set (SpatialH10 ⟨2, by decide⟩ Ω) :=
  {u | ∀ T ∈ M.val.cells, heatCellwiseDegreeLE ⟨2, by decide⟩ Ω p T u}

end SpaceTimeOptimality.Optimality
