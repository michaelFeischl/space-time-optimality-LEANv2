module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal

/-! Leaf sum E_I(S) and Binev's finite truncated spatial score. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount)

/-- Every actual leaf of the supplied physical forest contributes at its
own node address, independent of whether it was split in the fine solve. -/
noncomputable def planeNVBSearchCellForestPriceInternal (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) : NNReal :=
  ∑ n : Fin S.val.leafNodes.length, planeNVBSearchCellPriceInternal I M j p x hx f K s (S.val.leafNodes.get n)

/-- The search's finite error drops the fine time slabs outside the time
node and those on which the spatial address was never split. -/
noncomputable def planeNVBSearchCellTruncatedPriceInternal (n : PlaneNVBNode r) : NNReal := by
  classical
  exact ∑ i : Fin I.slabCount, if I.slab i⊆K.slab s ∧
    PlaneNVBTree.isInternalAt ((M i).val.refinement n.root) n.path then
    planeNVBSearchCellPriceInternal I M j p x hx f I i n else 0

theorem planeNVBSearchCellTruncatedPrice_zero_internal (n : PlaneNVBNode r)
    (h : ∀ i : Fin I.slabCount, I.slab i⊆K.slab s →
      ¬PlaneNVBTree.isInternalAt ((M i).val.refinement n.root) n.path) :
    planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s n=0 := by
  classical
  unfold planeNVBSearchCellTruncatedPriceInternal
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun h' => h i h'.1 h'.2)

noncomputable def planeNVBSearchCellTruncatedForestPriceInternal (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) : NNReal :=
  ∑ n : Fin S.val.leafNodes.length, planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s (S.val.leafNodes.get n)

end SpaceTimeOptimality.Optimality
