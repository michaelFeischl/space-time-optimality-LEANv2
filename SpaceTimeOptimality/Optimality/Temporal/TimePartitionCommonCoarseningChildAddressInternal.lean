module

public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningGradingInternal
import Mathlib.Tactic

public section

namespace SpaceTimeOptimality.Optimality.TimePartition

/-- The actual equal children of an m-adic slab have the expected next-depth
integer addresses, with no appeal to another refinement history. -/
theorem equalChildSlab_madic_address_internal
    {tEnd : {t : ℝ // 0 < t}} (k : {d : ℕ // 2 ≤ d})
    (P₀ S : TimePartition tEnd) (i : Fin P₀.slabCount)
    (s : Fin S.slabCount) (d n : ℕ)
    (hL : S.cut s.castSucc = P₀.cut i.castSucc +
      ((n : ℝ) / (temporalSubdivisionCount k : ℝ) ^ d) * P₀.slabLength i)
    (hR : S.cut s.succ = P₀.cut i.castSucc +
      (((n+1 : ℕ) : ℝ) / (temporalSubdivisionCount k : ℝ) ^ d) * P₀.slabLength i)
    (j : Fin (temporalSubdivisionCount k)) :
    S.equalChildSlab s k j =
      Set.Ioc (P₀.cut i.castSucc +
        (((n * temporalSubdivisionCount k + j.val : ℕ) : ℝ) /
          (temporalSubdivisionCount k : ℝ) ^ (d+1)) * P₀.slabLength i)
        (P₀.cut i.castSucc +
        ((((n * temporalSubdivisionCount k + j.val) + 1 : ℕ) : ℝ) /
          (temporalSubdivisionCount k : ℝ) ^ (d+1)) * P₀.slabLength i) := by
  let m := temporalSubdivisionCount k
  have hmNat : 0 < m := temporalSubdivisionCount_pos k
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (temporalSubdivisionCount_pos k)
  have hd : (m : ℝ)^d ≠ 0 := pow_ne_zero _ hm
  have hlen : S.slabLength s = P₀.slabLength i / (m : ℝ)^d := by
    rw [TimePartition.slabLength,hL,hR]
    have h := address_length_arithmetic_internal m n d hmNat (P₀.slabLength i)
    dsimp [m] at h ⊢
    convert h using 1; ring
  simp only [TimePartition.equalChildSlab, TimePartition.equalChildCut,
    Fin.val_castSucc, Fin.val_succ, hL, hlen]
  congr 1
  · exact address_child_left_arithmetic_internal m n j.val d hmNat
      (P₀.cut i.castSucc) (P₀.slabLength i)
  · exact address_child_right_arithmetic_internal m n j.val d hmNat
      (P₀.cut i.castSucc) (P₀.slabLength i)

end SpaceTimeOptimality.Optimality.TimePartition
