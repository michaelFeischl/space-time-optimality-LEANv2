module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FullGeneration
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CellsAnchor
public import Mathlib.Topology.MetricSpace.Bounded

/-! The literal physical diameter test for a uniform spatial floor. -/

@[expose] public section

open Set Metric

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

variable {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)

def uniformFloorQualifiesInternal (gStar : ℕ) (d : ℝ) (offset : ℕ) : Prop :=
  ∀ c∈(PlaneNVBMeshV2.fullGeneration a (gStar+offset)).val.cells,diam c^2≤d

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2
