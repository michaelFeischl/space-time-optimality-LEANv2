module

public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionStep
public import SpaceTimeOptimality.Optimality.Semantics.EqualChildSlab
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorActualChildGap

public section

namespace SpaceTimeOptimality.Optimality

private theorem fin_le_castSucc_or_succ_le {n : ℕ}
    (j : Fin n) (r : Fin (n + 1)) :
    r ≤ j.castSucc ∨ j.succ ≤ r := by
  by_cases h : r.val ≤ j.val
  · left
    exact Fin.le_iff_val_le_val.mpr (by simpa using h)
  · right
    exact Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ]; omega)

private theorem no_cut_between_equalChildCuts
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (i : Fin P.slabCount)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut i k))
    (j : Fin (temporalSubdivisionCount k))
    (x : Fin (Q.slabCount + 1))
    (hlo : P.equalChildCut i k j.castSucc < Q.cut x)
    (hhi : Q.cut x < P.equalChildCut i k j.succ) : False := by
  have hparentLeft : P.cut i.castSucc ≤ P.equalChildCut i k j.castSucc := by
    rw [← P.equalChildCut_zero i k]
    exact (P.equalChildCut_strictMono i k).monotone
      (Fin.le_iff_val_le_val.mpr (by simp))
  have hparentRight : P.equalChildCut i k j.succ ≤ P.cut i.succ := by
    rw [← P.equalChildCut_last i k]
    exact (P.equalChildCut_strictMono i k).monotone
      (Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ]; omega))
  have hx : Q.cut x ∈ Set.range P.cut ∪ Set.range (P.equalChildCut i k) := by
    rw [← hRange]
    exact ⟨x, rfl⟩
  rcases hx with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [← hr] at hlo hhi
    rcases fin_le_castSucc_or_succ_le i r with hri | hir
    · have hbound := P.cut_strictMono.monotone hri
      exact (not_lt_of_ge (hbound.trans hparentLeft)) hlo
    · have hbound := P.cut_strictMono.monotone hir
      exact (not_lt_of_ge (hparentRight.trans hbound)) hhi
  · rw [← hr] at hlo hhi
    rcases fin_le_castSucc_or_succ_le j r with hrj | hjr
    · have hbound := (P.equalChildCut_strictMono i k).monotone hrj
      exact (not_lt_of_ge hbound) hlo
    · have hbound := (P.equalChildCut_strictMono i k).monotone hjr
      exact (not_lt_of_ge hbound) hhi

/-- Each generated equal child of a performed time-section step is an actual
slab of the refined partition, with the same endpoints and duration. -/
theorem TimePartition.exists_actualEqualChildSlab
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (h : P.IsEqualMSectionStep Q k) :
    ∃ i : Fin P.slabCount,
      ∀ j : Fin (temporalSubdivisionCount k),
        ∃ q : Fin Q.slabCount,
          Q.cut q.castSucc = P.equalChildCut i k j.castSucc ∧
          Q.cut q.succ = P.equalChildCut i k j.succ ∧
          Q.slab q = P.equalChildSlab i k j ∧
          Q.slabLength q =
            P.slabLength i / (temporalSubdivisionCount k : ℝ) := by
  obtain ⟨i, _, hRange⟩ := h
  refine ⟨i, ?_⟩
  intro j
  have hloMem : P.equalChildCut i k j.castSucc ∈ Set.range Q.cut := by
    rw [hRange]
    exact Or.inr ⟨j.castSucc, rfl⟩
  have hhiMem : P.equalChildCut i k j.succ ∈ Set.range Q.cut := by
    rw [hRange]
    exact Or.inr ⟨j.succ, rfl⟩
  obtain ⟨a, ha⟩ := hloMem
  obtain ⟨b, hb⟩ := hhiMem
  have hchild : P.equalChildCut i k j.castSucc <
      P.equalChildCut i k j.succ :=
    (P.equalChildCut_strictMono i k)
      (Fin.castSucc_lt_succ_iff.mpr le_rfl)
  have hab : a < b := (Q.cut_strictMono.lt_iff_lt).mp (by simpa [← ha, ← hb] using hchild)
  have habSucc : b.val = a.val + 1 := by
    by_contra hneq
    have hgap : a.val + 1 < b.val := by omega
    let c : Fin (Q.slabCount + 1) := ⟨a.val + 1, by omega⟩
    have hac : a < c := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hcb : c < b := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hmidLo : P.equalChildCut i k j.castSucc < Q.cut c := by
      rw [← ha]
      exact Q.cut_strictMono hac
    have hmidHi : Q.cut c < P.equalChildCut i k j.succ := by
      rw [← hb]
      exact Q.cut_strictMono hcb
    exact no_cut_between_equalChildCuts P Q k i hRange j c hmidLo hmidHi
  let q : Fin Q.slabCount := ⟨a.val, by omega⟩
  have hqa : q.castSucc = a := Fin.ext (by rfl)
  have hqb : q.succ = b := Fin.ext (by simpa [q, Fin.val_succ] using habSucc.symm)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · simpa [hqa] using ha
  · simpa [hqb] using hb
  · simp only [TimePartition.slab, TimePartition.equalChildSlab]
    rw [hqa, hqb, ha, hb]
  · simp only [TimePartition.slabLength]
    rw [hqa, hqb, ha, hb]
    exact P.equalChildCut_succ_sub i k j

end SpaceTimeOptimality.Optimality
