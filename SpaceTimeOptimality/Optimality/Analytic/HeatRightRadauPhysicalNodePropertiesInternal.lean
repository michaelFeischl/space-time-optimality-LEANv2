module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSnocOrderInternal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Elementary geometry of the selected right-Radau nodes on an actual slab. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- Every selected physical node lies in its actual half-open time slab. -/
theorem TimePartition.rightRadauNode_mem_slab
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) (i : Fin (j + 2)) :
    P.rightRadauNode s j i ∈ P.slab s := by
  let U := heatRightRadauUnitRule_internal j
  let r₀ : Fin (j + 2) → ℝ := Fin.snoc U.1 1
  have hU := (heatRightRadau_unit_rule_iff j U).mp rfl
  rcases hU with ⟨_, hroots, _⟩
  have hunit : ∀ u : Fin (j + 2), 0 < r₀ u ∧ r₀ u ≤ 1 := by
    intro u
    induction u using Fin.lastCases with
    | last =>
        simp only [r₀, Fin.snoc_last]
        norm_num
    | cast u =>
        simpa only [r₀, Fin.snoc_castSucc] using
          ⟨(hroots u).1, le_of_lt (hroots u).2.1⟩
  have hab : P.cut s.castSucc < P.cut s.succ :=
    P.cut_strictMono s.castSucc_lt_succ
  have hd : 0 < P.cut s.succ - P.cut s.castSucc := sub_pos.mpr hab
  change P.cut s.castSucc < P.rightRadauNode s j i ∧
    P.rightRadauNode s j i ≤ P.cut s.succ
  constructor
  · dsimp [TimePartition.rightRadauNode, r₀]
    exact lt_add_of_pos_right _ (mul_pos hd (hunit i).1)
  · have hmul :
        (P.cut s.succ - P.cut s.castSucc) * r₀ i ≤
          (P.cut s.succ - P.cut s.castSucc) * 1 :=
      mul_le_mul_of_nonneg_left (hunit i).2 (le_of_lt hd)
    dsimp [TimePartition.rightRadauNode]
    dsimp [r₀] at hmul
    nlinarith

/-- The selected physical nodes increase strictly in their source order. -/
theorem TimePartition.rightRadauNode_strictMono
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    StrictMono (P.rightRadauNode s j) := by
  let U := heatRightRadauUnitRule_internal j
  have hU := (heatRightRadau_unit_rule_iff j U).mp rfl
  rcases hU with ⟨hri, hroots, _⟩
  have hr₀ : StrictMono (Fin.snoc U.1 1 : Fin (j + 2) → ℝ) :=
    heatRightRadau_snoc_strictMono_internal U.1 1 hri
      (fun u => (hroots u).2.1)
  have hd : 0 < P.cut s.succ - P.cut s.castSucc :=
    sub_pos.mpr (P.cut_strictMono s.castSucc_lt_succ)
  intro i i' hii'
  change P.cut s.castSucc +
      (P.cut s.succ - P.cut s.castSucc) *
        ((Fin.snoc U.1 1 : Fin (j + 2) → ℝ) i) <
    P.cut s.castSucc +
      (P.cut s.succ - P.cut s.castSucc) *
        ((Fin.snoc U.1 1 : Fin (j + 2) → ℝ) i')
  simpa only [add_comm] using
    add_lt_add_left (mul_lt_mul_of_pos_left (hr₀ hii') hd) (P.cut s.castSucc)

/-- Distinct selected physical node indices have distinct times. -/
theorem TimePartition.rightRadauNode_injective
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    Function.Injective (P.rightRadauNode s j) :=
  (P.rightRadauNode_strictMono s j).injective

/-- The last selected physical node is the actual right cut. -/
theorem TimePartition.rightRadauNode_last
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    P.rightRadauNode s j (Fin.last (j + 1)) = P.cut s.succ := by
  simp only [TimePartition.rightRadauNode, Fin.snoc_last]
  ring

/-- The first selected physical node lies strictly after the left cut. -/
theorem TimePartition.rightRadauNode_first_gt_left
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) :
    P.cut s.castSucc < P.rightRadauNode s j ⟨0, by omega⟩ :=
  (P.rightRadauNode_mem_slab s j ⟨0, by omega⟩).1

end SpaceTimeOptimality.Optimality
