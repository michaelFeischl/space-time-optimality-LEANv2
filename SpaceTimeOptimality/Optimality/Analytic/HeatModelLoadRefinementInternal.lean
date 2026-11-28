module

public import SpaceTimeOptimality.Optimality.Analytic.HeatModelLoadHasInitialH1CharacterizationInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingRefinementInternal

/-! Restriction of the physical load's weak time derivative to every actual
descendant slab of an equal-section refinement. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Weak H¹ of the pivoted H load on the original partition persists on
every descendant partition; the fine derivatives are obtained by restriction. -/
theorem HeatModelLoadHasInitialH1.of_refinement_internal
    {n : {d : ℕ // 0 < d}} {Ω : Opens (EuclideanSpace ℝ (Fin n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} {I Q : TimePartition T} {k : {q : ℕ // 2 ≤ q}}
    {f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))}
    (hf : HeatModelLoadHasInitialH1 n Ω T I f) (hQ : I.IsEqualMSectionRefinement k Q) :
    HeatModelLoadHasInitialH1 n Ω T Q f := by
  apply (heatModelLoadHasInitialH1_iff_ftc_internal n Ω T Q f).2
  obtain ⟨catalog,hcat⟩ := TimePartition.exists_timeForestCatalog_of_refinement hQ
  intro i
  obtain ⟨j,hj,_⟩ := hcat.tiling_slab_unique_initial_parent Q
    (fun l => hcat.roots_leaves_subset.2 (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩)) i
  have hlen := Q.cut_strictMono i.castSucc_lt_succ
  obtain ⟨hb,ha⟩ := (Ioc_subset_Ioc_iff hlen).mp hj
  exact (hf.existsUnique_derivative_on_subinterval n Ω T I f j ha hlen hb).exists

end SpaceTimeOptimality.Optimality
