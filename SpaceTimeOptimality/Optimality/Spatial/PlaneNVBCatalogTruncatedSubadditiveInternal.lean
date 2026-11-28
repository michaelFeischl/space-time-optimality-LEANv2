module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogTruncatedPriceBridgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellTruncatedSubadditiveInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogPresentationInternal

/-! Binary subadditivity for the actual catalog-indexed truncated spatial price.
A presenting slab is used only inside the proof; the weight has its literal
catalog meaning independently of every presentation. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (P F : TimePartition T) (M : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0, F.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P F C})
    (I : {q : ℝ × ℝ // q ∈ C.val}) (node : PlaneNVBNode r)

/-- Every genuine catalog node has the physical truncated-weight inequality
required by the conforming Binev search, with no added weight assumption. -/
theorem planeNVBCatalogSearchCellTruncatedPrice_children_le_internal :
    planeNVBCatalogSearchCellTruncatedPriceInternal P F M j p x hx f C I (node.child false) +
      planeNVBCatalogSearchCellTruncatedPriceInternal P F M j p x hx f C I (node.child true) ≤
      planeNVBCatalogSearchCellTruncatedPriceInternal P F M j p x hx f C I node := by
  obtain ⟨K, s, hI⟩ := C.property.node_has_partition_internal I.val I.property
  rw [planeNVBCatalogSearchCellTruncatedPrice_eq_of_endpoints_internal P F M j p x hx f C I _ K s hI,
    planeNVBCatalogSearchCellTruncatedPrice_eq_of_endpoints_internal P F M j p x hx f C I _ K s hI,
    planeNVBCatalogSearchCellTruncatedPrice_eq_of_endpoints_internal P F M j p x hx f C I _ K s hI]
  exact planeNVBSearchCellTruncatedPrice_children_le_internal F M j p x hx f K s node

end SpaceTimeOptimality.Optimality
