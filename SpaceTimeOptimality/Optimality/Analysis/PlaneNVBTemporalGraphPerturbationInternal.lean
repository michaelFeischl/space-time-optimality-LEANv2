module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal

/-! Finite-slab energy and graph-coordinate bounds for the selected planar
temporal perturbation. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Any finite selection of actual temporal slabs carries at most the full
global L² energy. -/
theorem TimePartition.selected_open_restrictions_sq_le_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : {t : ℝ // 0 < t}} (P : TimePartition T)
    (S : Finset (Fin P.slabCount))
    (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    (∑ q ∈ S, ‖P.overlayOpenRestrictInternal q g‖^2) ≤ ‖g‖^2 := by
  rw [P.norm_sq_sum_open_restrictions_internal g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun q _ _ => sq_nonneg _)

/-- The value coordinate is a summand of the true three-part graph norm. -/
theorem heatAmbientGraph_value_sq_le_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : {t : ℝ // 0 < t})
    (z : HeatAmbientGraphCoordinatesInternal n Ω T) :
    ‖z.fst.snd‖^2 ≤ ‖z‖^2 := by
  have hz := WithLp.prod_norm_sq_eq_of_L2 z
  have hf := WithLp.prod_norm_sq_eq_of_L2 z.fst
  nlinarith [sq_nonneg ‖z.fst.fst‖, sq_nonneg ‖z.snd‖]

/-- The common global value-class change of two selected planar solves is
bounded by their actual source-energy graph-coordinate change. -/
theorem planeNVBSelectedGraph_valueDiff_sq_le_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P Q : TimePartition T)
    (M : Fin P.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (N : Fin Q.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {d : ℕ // 1 ≤ d})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hxP : x ∈ planeNVBConformingFESpace p (M ⟨0, P.slabCount_pos⟩))
    (hxQ : x ∈ planeNVBConformingFESpace p (N ⟨0, Q.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    ‖(planeNVBSelectedAmbientXInternal Q N j p x hxQ f).val.1 -
      (planeNVBSelectedAmbientXInternal P M j p x hxP f).val.1‖^2 ≤
      ‖planeNVBSelectedGraphPointInternal Q N j p x hxQ f -
        planeNVBSelectedGraphPointInternal P M j p x hxP f‖^2 := by
  let z := planeNVBSelectedGraphPointInternal Q N j p x hxQ f -
    planeNVBSelectedGraphPointInternal P M j p x hxP f
  have h := heatAmbientGraph_value_sq_le_internal ⟨2, Nat.zero_lt_succ 1⟩ Ω T z
  have hz : z.fst.snd =
      (planeNVBSelectedAmbientXInternal Q N j p x hxQ f).val.1 -
      (planeNVBSelectedAmbientXInternal P M j p x hxP f).val.1 := by
    simp only [z, WithLp.sub_fst, WithLp.sub_snd,
      planeNVBSelectedGraphPointInternal, heatAmbientGraphPointInternal]
    rfl
  rw [hz] at h
  exact h

end SpaceTimeOptimality.Optimality
