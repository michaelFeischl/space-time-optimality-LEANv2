module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeAmbientInternal

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBSelectedAmbientXInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    HeatAmbientXFTCIntersection ⟨2, Nat.zero_lt_succ 1⟩ Ω T := by
  let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
  have hP : HeatPhysicalProjectedTimeEquationInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω I j
      (fun i => planeNVBConformingFESubmoduleInternal p (M i))
      (fun i => planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal I M i)) x f P :=
    (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose_spec.1
  exact (heatPhysicalProjectedTime_ambient_existsUnique_internal
    ⟨2, Nat.zero_lt_succ 1⟩ Ω I j _ _ x f P hP).choose

end SpaceTimeOptimality.Optimality
