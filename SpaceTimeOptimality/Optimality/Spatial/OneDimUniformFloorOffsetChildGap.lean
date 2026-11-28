module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffsetCharacterization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- An equal `m`-section child has a floor offset between its parent's offset
and the next uniform spatial generation, for the source range `2 ≤ m ≤ 4`. -/
theorem offset_child_gap
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t})
    (m : ℕ) (hm2 : 2 ≤ m) (hm4 : m ≤ 4) :
    let child : {t : ℝ // 0 < t} :=
      ⟨s.val / (m : ℝ), div_pos s.property (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm2))⟩
    offset domain rootCount gStar Cgrad CrCFL s ≤
      offset domain rootCount gStar Cgrad CrCFL child ∧
    offset domain rootCount gStar Cgrad CrCFL child ≤
      offset domain rootCount gStar Cgrad CrCFL s + 1 := by
  let child : {t : ℝ // 0 < t} :=
    ⟨s.val / (m : ℝ), div_pos s.property (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm2))⟩
  dsimp only
  let B : ℝ := (domain.right - domain.left) / (rootCount.val : ℝ)
  let T : ℝ := CrCFL.val * s.val / Cgrad.val
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm2)
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hm2)
  have hmfour : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
  have hT : 0 < T := by
    exact div_pos (mul_pos CrCFL.property s.property)
      (lt_of_lt_of_le zero_lt_one Cgrad.property)
  have hchildT : CrCFL.val * child.val / Cgrad.val = T / m := by
    dsimp [child, T]
    ring
  have hTmono : T / m ≤ T := by
    apply (div_le_iff₀ hmpos).2
    nlinarith [mul_nonneg (le_of_lt hT) (sub_nonneg.mpr hmone)]
  let qp := offset domain rootCount gStar Cgrad CrCFL s
  let qc := offset domain rootCount gStar Cgrad CrCFL child
  have hp := (qualifies_minimal_iff_eq_offset domain rootCount gStar Cgrad CrCFL s qp).2 rfl
  have hc := (qualifies_minimal_iff_eq_offset domain rootCount gStar Cgrad CrCFL child qc).2 rfl
  have hchild_to_parent (q : ℕ)
      (hq : qualifies domain rootCount gStar Cgrad CrCFL child q) :
      qualifies domain rootCount gStar Cgrad CrCFL s q := by
    change (B / (2 : ℝ) ^ (gStar + q)) ^ 2 ≤
      CrCFL.val * child.val / Cgrad.val at hq
    change (B / (2 : ℝ) ^ (gStar + q)) ^ 2 ≤ T
    rw [hchildT] at hq
    exact hq.trans hTmono
  have hparent_succ_to_child (q : ℕ)
      (hq : qualifies domain rootCount gStar Cgrad CrCFL s q) :
      qualifies domain rootCount gStar Cgrad CrCFL child (q + 1) := by
    change (B / (2 : ℝ) ^ (gStar + q)) ^ 2 ≤ T at hq
    change (B / (2 : ℝ) ^ (gStar + (q + 1))) ^ 2 ≤
      CrCFL.val * child.val / Cgrad.val
    rw [hchildT]
    have hstep : (B / (2 : ℝ) ^ (gStar + (q + 1))) ^ 2 =
        (B / (2 : ℝ) ^ (gStar + q)) ^ 2 / 4 := by
      rw [show gStar + (q + 1) = (gStar + q) + 1 by omega, pow_succ]
      ring
    rw [hstep]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hmpos).2
    have hx : 0 ≤ (B / (2 : ℝ) ^ (gStar + q)) ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (le_of_lt hmpos),
      mul_nonneg (le_of_lt hT) (sub_nonneg.mpr hmfour)]
  constructor
  · by_contra h
    have hlt : qc < qp := Nat.lt_of_not_ge h
    exact hp.2 qc hlt (hchild_to_parent qc hc.1)
  · by_contra h
    have hlt : qp + 1 < qc := Nat.lt_of_not_ge h
    exact hc.2 (qp + 1) hlt (hparent_succ_to_child qp hp.1)

end SpaceTimeOptimality.Optimality.OneDimUniformFloor
