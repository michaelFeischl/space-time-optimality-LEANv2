module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalLocalIndicator

/-! The measured Galerkin estimator on a physical planar mesh. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

/-- The nonnegative square root of the sum of all squared temporal and spatial indicators. -/
@[expose] noncomputable def physicalMeasuredEstimator
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (I₀ : TimePartition T) (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {n : ℕ // 1≤n}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T I₀ f) : ℝ :=
  Real.sqrt (∑ t,(Q.physicalLocalIndicatorSq I₀ j hI p x hx f hf t : ℝ))

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
