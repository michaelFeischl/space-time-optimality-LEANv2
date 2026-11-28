module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogSearchCellTruncatedPrice
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCatalogSearchCellPriceBridgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal

/-! Termwise equality of the catalog and physical-slab truncated prices,
with the same contained-fine-leaf and internal-spatial-node filter. -/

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

/-- The identical finite filters allow substitution of the exact fine-leaf prices. -/
theorem planeNVBCatalogSearchCellTruncatedPrice_eq_of_slab_internal
    (K : TimePartition T) (s : Fin K.slabCount)
    (hI : K.slab s = Ioc I.val.1 I.val.2) :
    planeNVBCatalogSearchCellTruncatedPriceInternal P F M j p x hx f C I node =
      planeNVBSearchCellTruncatedPriceInternal F M j p x hx f K s node := by
  classical
  unfold planeNVBCatalogSearchCellTruncatedPriceInternal planeNVBSearchCellTruncatedPriceInternal
  rw [hI]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun z : NNReal =>
    if F.slab i ⊆ Ioc I.val.1 I.val.2 ∧
      PlaneNVBTree.isInternalAt ((M i).val.refinement node.root) node.path then z else 0)
    (planeNVBCatalogSearchCellPrice_eq_fine_leaf_internal P F M j p x hx f C node i)

/-- Equality of the actual endpoints suffices for the full truncated-price bridge. -/
theorem planeNVBCatalogSearchCellTruncatedPrice_eq_of_endpoints_internal
    (K : TimePartition T) (s : Fin K.slabCount)
    (hI : (K.cut s.castSucc, K.cut s.succ) = I.val) :
    planeNVBCatalogSearchCellTruncatedPriceInternal P F M j p x hx f C I node =
      planeNVBSearchCellTruncatedPriceInternal F M j p x hx f K s node := by
  apply planeNVBCatalogSearchCellTruncatedPrice_eq_of_slab_internal P F M j p x hx f C I node K s
  exact congrArg₂ Ioc (congrArg Prod.fst hI) (congrArg Prod.snd hI)

end SpaceTimeOptimality.Optimality
