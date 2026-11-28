module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedAmbientXInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal

/-! The physical source-energy graph coordinates of the actual selected
global planar projected Radau solution. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBSelectedGraphPointInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    HeatAmbientGraphCoordinatesInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T :=
  heatAmbientGraphPointInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T
    (planeNVBSelectedAmbientXInternal I M j p x hx f)

end SpaceTimeOptimality.Optimality
