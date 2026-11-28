module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningNeighborInternal
import Mathlib.Tactic

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- A cross-laminar common-cut partition inherits the same one-sided forward
grading from both inputs. -/
theorem common_cut_forwardGraded_of_laminar_internal
    {tEnd : {t : ℝ // 0 < t}} (Q F C : TimePartition tEnd)
    (hC : (List.ofFn C.cut).toFinset =
      (List.ofFn Q.cut).toFinset ∩ (List.ofFn F.cut).toFinset)
    (hLam : ∀ q : Fin Q.slabCount, ∀ f : Fin F.slabCount,
      Q.slab q ⊆ F.slab f ∨ F.slab f ⊆ Q.slab q ∨
        Disjoint (Q.slab q) (F.slab f))
    (Cgrad : {c : ℝ // 1 ≤ c})
    (hQgrad : Q.IsForwardGraded Cgrad)
    (hFgrad : F.IsForwardGraded Cgrad) :
    C.IsForwardGraded Cgrad := by
  intro c d hsucc
  have hQcuts : (List.ofFn C.cut).toFinset ⊆ (List.ofFn Q.cut).toFinset := by
    rw [hC]
    exact Finset.inter_subset_left
  have hFcuts : (List.ofFn C.cut).toFinset ⊆ (List.ofFn F.cut).toFinset := by
    rw [hC]
    exact Finset.inter_subset_right
  rcases common_cut_leaf_supplier_of_laminar_internal Q F C hC hLam d with
      ⟨q,hq⟩ | ⟨f,hf⟩
  · obtain ⟨qp,hqpSucc,_,_,_,_,hqpLen⟩ :=
      right_supplier_predecessor_internal C Q hQcuts c d hsucc q hq
    have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (C.cut_strictMono d.castSucc_lt_succ))).mp hq
    have hlenEq : C.slabLength d = Q.slabLength q := by
      rw [TimePartition.slabLength, TimePartition.slabLength, he.1, he.2]
    calc
      C.slabLength d = Q.slabLength q := hlenEq
      _ ≤ Cgrad.val * Q.slabLength qp := hQgrad qp q hqpSucc
      _ ≤ Cgrad.val * C.slabLength c :=
        mul_le_mul_of_nonneg_left hqpLen (le_trans zero_le_one Cgrad.property)
  · obtain ⟨fp,hfpSucc,_,_,_,_,hfpLen⟩ :=
      right_supplier_predecessor_internal C F hFcuts c d hsucc f hf
    have he := (Set.Ioc_eq_Ioc_iff
      (Or.inl (C.cut_strictMono d.castSucc_lt_succ))).mp hf
    have hlenEq : C.slabLength d = F.slabLength f := by
      rw [TimePartition.slabLength, TimePartition.slabLength, he.1, he.2]
    calc
      C.slabLength d = F.slabLength f := hlenEq
      _ ≤ Cgrad.val * F.slabLength fp := hFgrad fp f hfpSucc
      _ ≤ Cgrad.val * C.slabLength c :=
        mul_le_mul_of_nonneg_left hfpLen (le_trans zero_le_one Cgrad.property)

/-- The actual equal-section common coarsening inherits forward grading with
no additional cross-history premise. -/
theorem commonCutPartition_forwardGraded_internal
    {tEnd : {t : ℝ // 0 < t}} (k : {d : ℕ // 2 ≤ d})
    (P₀ Q F : TimePartition tEnd)
    (hQ : P₀.IsEqualMSectionRefinement k Q)
    (hF : P₀.IsEqualMSectionRefinement k F)
    (Cgrad : {c : ℝ // 1 ≤ c})
    (hQgrad : Q.IsForwardGraded Cgrad)
    (hFgrad : F.IsForwardGraded Cgrad) :
    (commonCutPartitionInternal Q F).IsForwardGraded Cgrad := by
  exact common_cut_forwardGraded_of_laminar_internal Q F
    (commonCutPartitionInternal Q F) (commonCutPartitionInternal_cuts Q F)
    (independent_equalMSection_leaves_laminar_internal k P₀ Q F hQ hF)
    Cgrad hQgrad hFgrad

end SpaceTimeOptimality.Optimality.TimePartition
