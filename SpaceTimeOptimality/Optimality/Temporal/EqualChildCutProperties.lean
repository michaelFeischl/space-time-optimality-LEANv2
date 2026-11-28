module

public import SpaceTimeOptimality.Optimality.Semantics.EqualChildCut

public section

namespace SpaceTimeOptimality.Optimality

theorem temporalSubdivisionCount_pos (k : {k : ℕ // 2 ≤ k}) :
    0 < temporalSubdivisionCount k := by
  unfold temporalSubdivisionCount
  exact lt_of_lt_of_le (by decide : 0 < 2) (le_max_left 2 (6 - k.val))

theorem TimePartition.equalChildCut_zero {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k}) :
    P.equalChildCut i k ⟨0, Nat.zero_lt_succ _⟩ = P.cut i.castSucc := by
  simp [TimePartition.equalChildCut]

theorem TimePartition.equalChildCut_last {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k}) :
    P.equalChildCut i k ⟨temporalSubdivisionCount k, Nat.lt_succ_self _⟩ =
      P.cut i.succ := by
  have hm : (temporalSubdivisionCount k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (temporalSubdivisionCount_pos k))
  simp [TimePartition.equalChildCut, hm, TimePartition.slabLength]

theorem TimePartition.slabLength_pos {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount) :
    0 < P.slabLength i := by
  exact sub_pos.mpr (P.cut_strictMono i.castSucc_lt_succ)

theorem TimePartition.equalChildCut_strictMono {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k}) :
    StrictMono (P.equalChildCut i k) := by
  intro j₁ j₂ hj
  have hn : (0 : ℝ) < temporalSubdivisionCount k := by
    exact_mod_cast temporalSubdivisionCount_pos k
  have hlen := P.slabLength_pos i
  have hj' : (j₁.val : ℝ) < (j₂.val : ℝ) := by
    exact_mod_cast hj
  unfold TimePartition.equalChildCut
  exact add_lt_add_right
    (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hj' hn) hlen)
    (P.cut i.castSucc)

end SpaceTimeOptimality.Optimality
