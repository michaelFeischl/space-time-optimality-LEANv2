module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedSpatial
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CellsAnchor
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
public import Mathlib.Topology.MetricSpace.Bounded

/-! The physical forward-grading and reduced-cell reverse-CFL inequalities. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

/-- The two source admissibility inequalities; generated-refinement reachability
is a separate condition on the class of comparison meshes. -/
def PlaneNVBSpaceTimeMeshV2.IsAdmissibleInternal
    {Ω : TopologicalSpace.Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) : Prop :=
  Q.time.IsForwardGraded Cg ∧ ∀ i,∀ c∈(planeNVBReducedSpatialInternal Q.time Q.spatial i).val.cells,
    Metric.diam c^2≤Cr.val*Q.time.slabLength i

end SpaceTimeOptimality.Optimality
