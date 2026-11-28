module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicator

/-! The physical spatial estimator summed over all cells of one slab. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Every physical cell contributes its complete per-prism indicator, including
its own interior-facet terms and outgoing reduced-cell weights. -/
noncomputable def planeNVBFECollectiveSpatialIndicatorSqInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) : NNReal :=
  ⟨∑ n : Fin (M i).val.leafNodes.length,
      (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val,
    Finset.sum_nonneg (fun _n _ => NNReal.coe_nonneg _)⟩

end SpaceTimeOptimality.Optimality
