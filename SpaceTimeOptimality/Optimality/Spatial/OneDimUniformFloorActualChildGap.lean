module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffsetChildGap
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties
public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
import Mathlib.Tactic.Ring

public section

namespace SpaceTimeOptimality.Optimality

/-- The source's `m = max 2 (6-k)` always lies between two and four. -/
theorem temporalSubdivisionCount_le_four (k : {k : ℕ // 2 ≤ k}) :
    temporalSubdivisionCount k ≤ 4 := by
  unfold temporalSubdivisionCount
  omega

/-- The actual consecutive cuts of one equal child have the source length
`|I| / m`; this holds for every child index. -/
theorem TimePartition.equalChildCut_succ_sub
    {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k}) (j : Fin (temporalSubdivisionCount k)) :
    P.equalChildCut i k j.succ - P.equalChildCut i k j.castSucc =
      P.slabLength i / (temporalSubdivisionCount k : ℝ) := by
  simp only [TimePartition.equalChildCut, Fin.val_succ, Fin.val_castSucc]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

end SpaceTimeOptimality.Optimality

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- For one actual equal child of a source temporal subdivision, its floor
offset lies between the parent's offset and the next spatial generation. -/
theorem offset_actualEqualChild_gap
    {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (i : Fin P.slabCount)
    (k : {k : ℕ // 2 ≤ k}) (j : Fin (temporalSubdivisionCount k))
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) :
    let parent : {s : ℝ // 0 < s} := ⟨P.slabLength i, P.slabLength_pos i⟩
    let child : {s : ℝ // 0 < s} :=
      ⟨P.equalChildCut i k j.succ - P.equalChildCut i k j.castSucc,
        sub_pos.mpr
          (P.equalChildCut_strictMono i k
            (Fin.castSucc_lt_succ_iff.mpr le_rfl))⟩
    offset domain rootCount gStar Cgrad CrCFL parent ≤
      offset domain rootCount gStar Cgrad CrCFL child ∧
    offset domain rootCount gStar Cgrad CrCFL child ≤
      offset domain rootCount gStar Cgrad CrCFL parent + 1 := by
  let parent : {s : ℝ // 0 < s} := ⟨P.slabLength i, P.slabLength_pos i⟩
  let child : {s : ℝ // 0 < s} :=
    ⟨P.equalChildCut i k j.succ - P.equalChildCut i k j.castSucc,
      sub_pos.mpr
        (P.equalChildCut_strictMono i k
          (Fin.castSucc_lt_succ_iff.mpr le_rfl))⟩
  dsimp only
  have hm2 : 2 ≤ temporalSubdivisionCount k := by
    unfold temporalSubdivisionCount
    exact le_max_left _ _
  have hm4 : temporalSubdivisionCount k ≤ 4 := temporalSubdivisionCount_le_four k
  have hmpos : (0 : ℝ) < temporalSubdivisionCount k := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm2
  let standardChild : {s : ℝ // 0 < s} :=
    ⟨parent.val / (temporalSubdivisionCount k : ℝ), div_pos parent.property hmpos⟩
  have hchild : child = standardChild := by
    apply Subtype.ext
    exact P.equalChildCut_succ_sub i k j
  have hgap := offset_child_gap domain rootCount gStar Cgrad CrCFL parent
    (temporalSubdivisionCount k) hm2 hm4
  change offset domain rootCount gStar Cgrad CrCFL parent ≤
      offset domain rootCount gStar Cgrad CrCFL standardChild ∧
    offset domain rootCount gStar Cgrad CrCFL standardChild ≤
      offset domain rootCount gStar Cgrad CrCFL parent + 1 at hgap
  rw [← hchild] at hgap
  exact hgap

/-- A performed equal-section step has a selected parent slab, and every
one of its generated equal children obeys the one-generation floor gap. -/
theorem offset_gap_of_equalMSectionStep
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (h : P.IsEqualMSectionStep Q k)
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) :
    ∃ i : Fin P.slabCount, ∀ j : Fin (temporalSubdivisionCount k),
      let parent : {s : ℝ // 0 < s} := ⟨P.slabLength i, P.slabLength_pos i⟩
      let child : {s : ℝ // 0 < s} :=
        ⟨P.equalChildCut i k j.succ - P.equalChildCut i k j.castSucc,
          sub_pos.mpr
            (P.equalChildCut_strictMono i k
              (Fin.castSucc_lt_succ_iff.mpr le_rfl))⟩
      offset domain rootCount gStar Cgrad CrCFL parent ≤
        offset domain rootCount gStar Cgrad CrCFL child ∧
      offset domain rootCount gStar Cgrad CrCFL child ≤
        offset domain rootCount gStar Cgrad CrCFL parent + 1 := by
  obtain ⟨i, _, _⟩ := h
  exact ⟨i, fun j => offset_actualEqualChild_gap P i k j domain rootCount
    gStar Cgrad CrCFL⟩

end SpaceTimeOptimality.Optimality.OneDimUniformFloor
