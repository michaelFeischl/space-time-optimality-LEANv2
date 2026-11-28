module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellSubadditiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal

/-! Binev's actually truncated finite weight inherits spatial bisection
subadditivity even when one fine-slab child is absent from the support. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem internal_parent (z : BinaryTree Unit) (path : List Bool) (d : Bool)
    (h : PlaneNVBTree.isInternalAt z (path++[d])) : PlaneNVBTree.isInternalAt z path := by
  induction path generalizing z with
  | nil =>
    cases z with
    | nil => exact False.elim h
    | node u l r => cases u; trivial
  | cons e q ih =>
    cases z with
    | nil => exact False.elim h
    | node u l r =>
      cases u
      cases e
      · exact ih l h
      · exact ih r h

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (n : PlaneNVBNode r)

theorem planeNVBSearchCellTruncatedPrice_children_le_internal :
    planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s (n.child false)+
      planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s (n.child true)≤
      planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s n := by
  classical
  unfold planeNVBSearchCellTruncatedPriceInternal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let P := fun m : PlaneNVBNode r => I.slab i⊆K.slab s ∧
    PlaneNVBTree.isInternalAt ((M i).val.refinement m.root) m.path
  let E := fun m => planeNVBSearchCellPriceInternal I M j p x hx f I i m
  change (if P (n.child false) then E (n.child false) else 0)+
    (if P (n.child true) then E (n.child true) else 0) ≤ (if P n then E n else 0)
  by_cases hp : P n
  · rw [if_pos hp]
    have he (d : Bool) : (if P (n.child d) then E (n.child d) else 0)≤E (n.child d) := by
      split
      · rfl
      · exact bot_le
    exact (add_le_add (he false) (he true)).trans (planeNVBSearchCellPrice_children_le_internal I M j p x hx f I i n)
  · have hc (d : Bool) : ¬P (n.child d) := fun h => hp ⟨h.1,internal_parent _ n.path d h.2⟩
    simp only [if_neg hp,if_neg (hc false),if_neg (hc true),zero_add,le_refl]

end SpaceTimeOptimality.Optimality
