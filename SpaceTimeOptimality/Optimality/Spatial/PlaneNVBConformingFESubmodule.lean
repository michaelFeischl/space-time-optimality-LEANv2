module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialValueGerm
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellSobolevValueGerm
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CellsAnchor

/-! The conforming polynomial submodule on actual planar NVB leaf cells. -/

@[expose] public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω₂ : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω₂ : Set NVBPlane) r}

/-- The planar submodule uses the physical leaf enumeration of the
conforming NVB mesh. -/
noncomputable def planeNVBConformingFESubmoduleInternal (p : {q : ℕ // 1 ≤ q})
    (M : PlaneNVBMeshV2 (Ω₂ : Set NVBPlane) r a) :
    Submodule ℝ (SpatialH10 ⟨2,by decide⟩ Ω₂) :=
  ⨅ i, (LinearMap.range
    (heatCellPolynomialValueGermInternal ⟨2,by decide⟩ Ω₂ p (M.val.cells.get i))).comap
    (heatCellSobolevValueGermInternal ⟨2,by decide⟩ Ω₂ (M.val.cells.get i))

end SpaceTimeOptimality.Optimality
