module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellTimeRegroupInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellOmittedSlabInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellTruncatedBoundInternal

/-! The total discarded physical price on a planar tiling is at most the
fine spatial estimator squared, with unit constant. -/

public section

open Set MeasureTheory TopologicalSpace Classical

namespace SpaceTimeOptimality.Optimality

theorem planeNVBSearchCell_dropped_mass_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (S : Fin K.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (parent : Fin I.slabCount → Fin K.slabCount) (ht : ∀ i,I.slab i⊆K.slab (parent i)) :
    let dropped := ∑ s,((planeNVBSearchCellForestPriceInternal I M j p x hx f K s (S s) : ℝ)-
      (planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s (S s) : ℝ))
    0≤dropped ∧ dropped≤∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal I M j p x hx f i n : ℝ) := by
  intro dropped
  constructor
  · exact Finset.sum_nonneg fun s _ => sub_nonneg.mpr (by
      exact_mod_cast planeNVBSearchCellTruncatedForestPrice_le_internal I M j p x hx f K s (S s))
  unfold dropped
  rw [Finset.sum_sub_distrib,planeNVBSearchCell_fullPrice_retile_internal I M j p x hx f K S parent ht,
    planeNVBSearchCell_truncatedPrice_retile_internal I M j p x hx f K S parent ht,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  let mesh := S (parent i)
  let node := fun k => mesh.val.leafNodes.get k
  let P := fun k => PlaneNVBTree.isInternalAt ((M i).val.refinement (node k).root) (node k).path
  let E := fun k => (planeNVBSearchCellPriceInternal I M j p x hx f I i (node k) : ℝ)
  have eq : (planeNVBSearchCellForestPriceInternal I M j p x hx f I i mesh : ℝ)=∑ k,E k := by
    unfold planeNVBSearchCellForestPriceInternal
    exact NNReal.coe_sum Finset.univ _
  change (planeNVBSearchCellForestPriceInternal I M j p x hx f I i mesh : ℝ)-
    (∑ k,if P k then E k else 0)≤_
  rw [eq,← Finset.sum_sub_distrib]
  calc
    _ = ∑ k∈Finset.univ.filter (fun k => ¬P k),E k := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : P k <;> simp [h]
    _ ≤ _ := planeNVBSearchCell_omitted_slab_le_indicator_internal I M j p x hx f i mesh

end SpaceTimeOptimality.Optimality
