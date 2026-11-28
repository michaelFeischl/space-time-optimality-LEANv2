module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialIndicator
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorValue
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeIndicatorCharacterization

/-! The full temporal-plus-spatial estimator on one physical slab. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- The original-load slab estimator for every source Y_I field: temporal
defect and data oscillation plus all physical spatial prism contributions. -/
noncomputable def planeNVBFEFullSlabIndicatorSqInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I₀ I : TimePartition T) (j : ℕ)
    (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ I)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f) : NNReal :=
  planeNVBFETimeIndicatorSqInternal I₀ I j hI M p i B f hf +
    planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i B f

end SpaceTimeOptimality.Optimality
