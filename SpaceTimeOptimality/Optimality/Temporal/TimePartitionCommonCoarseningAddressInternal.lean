module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningCutsInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement
import Mathlib.Tactic

open Set

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- Integer address arithmetic for the left endpoint of one equal child. -/
theorem address_child_left_arithmetic_internal (m n j d : ℕ) (hm : 0 < m)
    (a L : ℝ) :
    a + ((n : ℝ) / (m : ℝ) ^ d) * L +
      ((j : ℝ) / (m : ℝ)) * (L / (m : ℝ) ^ d) =
    a + (((n * m + j : ℕ) : ℝ) / (m : ℝ) ^ (d + 1)) * L := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hpR : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ hmR
  rw [pow_succ]
  push_cast
  field_simp
  ring

/-- Integer address arithmetic for the right endpoint of one equal child. -/
theorem address_child_right_arithmetic_internal (m n j d : ℕ) (hm : 0 < m)
    (a L : ℝ) :
    a + ((n : ℝ) / (m : ℝ) ^ d) * L +
      (((j + 1 : ℕ) : ℝ) / (m : ℝ)) * (L / (m : ℝ) ^ d) =
    a + ((((n * m + j) + 1 : ℕ) : ℝ) / (m : ℝ) ^ (d + 1)) * L := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hpR : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ hmR
  rw [pow_succ]
  push_cast
  field_simp
  ring

/-- The positive length of one m-adic address interval. -/
theorem address_length_arithmetic_internal (m n d : ℕ) (hm : 0 < m)
    (L : ℝ) :
    (L * ((n + 1 : ℕ) : ℝ) / (m : ℝ) ^ d) -
      (L * (n : ℝ) / (m : ℝ) ^ d) = L / (m : ℝ) ^ d := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hpR : (m : ℝ) ^ d ≠ 0 := pow_ne_zero _ hmR
  push_cast
  field_simp
  ring

/-- Every actual equal-section leaf has an integer address on one initial
root's fixed `m`-adic grid. The two endpoints use the same address. -/
theorem reachable_slab_madic_address_internal
    {tEnd : {t : ℝ // 0 < t}} (k : {d : ℕ // 2 ≤ d})
    (P₀ Q : TimePartition tEnd) (h : P₀.IsEqualMSectionRefinement k Q) :
    ∀ q : Fin Q.slabCount,
      ∃ (i : Fin P₀.slabCount) (d n : ℕ),
        Q.slab q ⊆ P₀.slab i ∧
        Q.cut q.castSucc = P₀.cut i.castSucc +
          ((n : ℝ) / (temporalSubdivisionCount k : ℝ) ^ d) * P₀.slabLength i ∧
        Q.cut q.succ = P₀.cut i.castSucc +
          (((n + 1 : ℕ) : ℝ) / (temporalSubdivisionCount k : ℝ) ^ d) *
            P₀.slabLength i := by
  let m := temporalSubdivisionCount k
  have hm : 0 < m := temporalSubdivisionCount_pos k
  change Relation.ReflTransGen (fun A B : TimePartition tEnd =>
    A.IsEqualMSectionStep B k) P₀ Q at h
  induction h with
  | refl =>
      intro q
      refine ⟨q, 0, 0, Set.Subset.rfl, ?_, ?_⟩
      · simp
      · simp only [pow_zero, Nat.cast_one, Nat.zero_add,
          div_one, one_mul, TimePartition.slabLength]
        ring
  | @tail S R _ hstep ih =>
      obtain ⟨split, _, hclass⟩ := S.classify_actualEqualMSectionSlab R k hstep
      intro q
      rcases hclass q with ⟨j, hchild⟩ | ⟨s, _, hsame⟩
      · obtain ⟨i,d,n,hparent,hL,hR⟩ := ih split
        have he := (Ioc_eq_Ioc_iff
          (Or.inl (R.cut_strictMono q.castSucc_lt_succ))).mp hchild
        have hlen : S.slabLength split = P₀.slabLength i / (m : ℝ) ^ d := by
          rw [TimePartition.slabLength, hL, hR]
          have h := address_length_arithmetic_internal m n d hm (P₀.slabLength i)
          dsimp [m] at h ⊢
          convert h using 1; ring
        refine ⟨i, d+1, n*m+j.val, ?_, ?_, ?_⟩
        · exact (hchild ▸ S.equalChildSlab_subset_parent k split j).trans hparent
        · rw [he.1]
          simp only [TimePartition.equalChildCut, Fin.val_castSucc, hL, hlen]
          exact address_child_left_arithmetic_internal m n j.val d hm
            (P₀.cut i.castSucc) (P₀.slabLength i)
        · rw [he.2]
          simp only [TimePartition.equalChildCut, Fin.val_succ, hL, hlen]
          exact address_child_right_arithmetic_internal m n j.val d hm
            (P₀.cut i.castSucc) (P₀.slabLength i)
      · obtain ⟨i,d,n,hparent,hL,hR⟩ := ih s
        have he := (Ioc_eq_Ioc_iff
          (Or.inl (R.cut_strictMono q.castSucc_lt_succ))).mp hsame
        exact ⟨i,d,n,hsame ▸ hparent,he.1.trans hL,he.2.trans hR⟩

end SpaceTimeOptimality.Optimality.TimePartition
