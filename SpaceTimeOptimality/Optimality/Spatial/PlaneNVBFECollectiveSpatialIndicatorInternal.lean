module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialIndicator

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismPerturbationInternal

/-! The complete spatial indicator on one actual slab and its same-load
reverse triangle bound, including every physical prism. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem aggregate {ι : Type*} [Fintype ι]
    (a b c : ι → ℝ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (hc : ∀ i,0≤c i)
    (h : ∀ i,|Real.sqrt (a i)-Real.sqrt (b i)|≤Real.sqrt (c i)) :
    |Real.sqrt (∑ i,a i)-Real.sqrt (∑ i,b i)|≤Real.sqrt (∑ i,c i) := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (a i))
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => Real.sqrt (b i))
  have hnx : ‖x‖=Real.sqrt (∑ i,a i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [x,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ha _)]
  have hny : ‖y‖=Real.sqrt (∑ i,b i) := by
    rw [EuclideanSpace.norm_eq]
    simp only [y,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hb _)]
  rw [← hnx,← hny]
  apply (abs_norm_sub_norm_le x y).trans
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (Finset.sum_nonneg (fun i _ => hc i))]
  apply Finset.sum_le_sum
  intro i _
  have hi := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa only [PiLp.sub_apply,x,y,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hc i)] using hi


variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B D : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))

/-- Complete physical per-cell expansion of the collective square. -/
theorem planeNVBFECollectiveSpatialIndicatorSq_eq_internal :
    (planeNVBFECollectiveSpatialIndicatorSqInternal I M p k i B f).val =
      ∑ n : Fin (M i).val.leafNodes.length,
        (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val := rfl

/-- On the same physical slab and load, the full spatial indicator
changes by at most the zero-load indicator of the trial difference. -/
theorem planeNVBFECollectiveSpatialIndicator_reverseTriangle_internal :
    |Real.sqrt (planeNVBFECollectiveSpatialIndicatorSqInternal I M p k i B f).val -
      Real.sqrt (planeNVBFECollectiveSpatialIndicatorSqInternal I M p k i D f).val| ≤
      Real.sqrt (planeNVBFECollectiveSpatialIndicatorSqInternal I M p k i (B-D) 0).val := by
  change |Real.sqrt (∑ n,(planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val)-
      Real.sqrt (∑ n,(planeNVBFEPrismSpatialIndicatorSqInternal I M p k i D f n).val)| ≤
      Real.sqrt (∑ n,(planeNVBFEPrismSpatialIndicatorSqInternal I M p k i (B-D) 0 n).val)
  exact aggregate _ _ _ (fun n => NNReal.coe_nonneg _)
    (fun n => NNReal.coe_nonneg _) (fun n => NNReal.coe_nonneg _)
    (fun n => planeNVBFEPrismSpatialIndicator_reverseTriangle_internal I M p k i B D f n)

/-- At the actual selected FE lift the collective square equals the sum
of the installed selected physical per-prism indicators. -/
theorem planeNVBFECollectiveSpatialIndicatorSq_selected_internal
    (j : ℕ) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩)) :
    planeNVBFECollectiveSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i
      ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
        planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩ f =
      ∑ n : Fin (M i).val.leafNodes.length,
        planeNVBSpatialIndicatorSqInternal I M j p x hx f i n := by
  apply Subtype.ext
  change (∑ n,(planeNVBFEPrismSpatialIndicatorSqInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i
      ⟨planeNVBProjectedTimeFELiftInternal I M j p x hx f i,
        planeNVBProjectedTimeFELift_mem_slabTrial_internal I M p i j x hx f⟩ f n).val) = _
  simp only [planeNVBFEPrismSpatialIndicatorSq_selected_internal]
  exact (NNReal.coe_sum _ _).symm

end SpaceTimeOptimality.Optimality
