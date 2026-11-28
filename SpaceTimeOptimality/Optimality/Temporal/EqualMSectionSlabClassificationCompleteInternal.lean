module

public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationInternal

public section

namespace SpaceTimeOptimality.Optimality

private theorem no_cut_between_fixed_children
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split : Fin P.slabCount)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut split k))
    (j : Fin (temporalSubdivisionCount k))
    (x : Fin (Q.slabCount + 1))
    (hlo : P.equalChildCut split k j.castSucc < Q.cut x)
    (hhi : Q.cut x < P.equalChildCut split k j.succ) : False := by
  have hparentLeft : P.cut split.castSucc ≤
      P.equalChildCut split k j.castSucc := by
    rw [← P.equalChildCut_zero split k]
    exact (P.equalChildCut_strictMono split k).monotone
      (Fin.le_iff_val_le_val.mpr (by simp))
  have hparentRight : P.equalChildCut split k j.succ ≤
      P.cut split.succ := by
    rw [← P.equalChildCut_last split k]
    exact (P.equalChildCut_strictMono split k).monotone (Fin.le_last _)
  have hx : Q.cut x ∈ Set.range P.cut ∪
      Set.range (P.equalChildCut split k) := by
    rw [← hRange]
    exact ⟨x, rfl⟩
  rcases hx with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [← hr] at hlo hhi
    by_cases h : r.val ≤ split.val
    · have hidx : r ≤ split.castSucc := Fin.le_iff_val_le_val.mpr h
      have hbound := (P.cut_strictMono.monotone hidx).trans hparentLeft
      exact (not_lt_of_ge hbound) hlo
    · have hidx : split.succ ≤ r :=
        Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ]; omega)
      have hbound := hparentRight.trans (P.cut_strictMono.monotone hidx)
      exact (not_lt_of_ge hbound) hhi
  · rw [← hr] at hlo hhi
    by_cases h : r.val ≤ j.val
    · have hidx : r ≤ j.castSucc := Fin.le_iff_val_le_val.mpr h
      exact (not_lt_of_ge
        ((P.equalChildCut_strictMono split k).monotone hidx)) hlo
    · have hidx : j.succ ≤ r :=
        Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ]; omega)
      exact (not_lt_of_ge
        ((P.equalChildCut_strictMono split k).monotone hidx)) hhi

/-- Each named child of an explicitly chosen split is an actual refined slab. -/
theorem TimePartition.exists_actualEqualChildSlab_fixed
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split : Fin P.slabCount)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut split k))
    (j : Fin (temporalSubdivisionCount k)) :
    ∃ q : Fin Q.slabCount,
      Q.cut q.castSucc = P.equalChildCut split k j.castSucc ∧
      Q.cut q.succ = P.equalChildCut split k j.succ ∧
      Q.slab q = P.equalChildSlab split k j := by
  have hloMem : P.equalChildCut split k j.castSucc ∈ Set.range Q.cut := by
    rw [hRange]
    exact Or.inr ⟨j.castSucc, rfl⟩
  have hhiMem : P.equalChildCut split k j.succ ∈ Set.range Q.cut := by
    rw [hRange]
    exact Or.inr ⟨j.succ, rfl⟩
  obtain ⟨a, ha⟩ := hloMem
  obtain ⟨b, hb⟩ := hhiMem
  have hab : a < b := by
    apply (Q.cut_strictMono.lt_iff_lt).mp
    rw [ha, hb]
    exact P.equalChildCut_strictMono split k j.castSucc_lt_succ
  have habSucc : b.val = a.val + 1 := by
    by_contra hneq
    have hgap : a.val + 1 < b.val := by omega
    let c : Fin (Q.slabCount + 1) := ⟨a.val + 1, by omega⟩
    have hac : a < c := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hcb : c < b := Fin.lt_def.mpr (by dsimp [c]; omega)
    exact no_cut_between_fixed_children P Q k split hRange j c
      (by rw [← ha]; exact Q.cut_strictMono hac)
      (by rw [← hb]; exact Q.cut_strictMono hcb)
  let q : Fin Q.slabCount := ⟨a.val, by omega⟩
  have hqa : q.castSucc = a := Fin.ext (by rfl)
  have hqb : q.succ = b := Fin.ext (by simpa [q, Fin.val_succ] using habSucc.symm)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [hqa] using ha
  · simpa [hqb] using hb
  · simp only [TimePartition.slab, TimePartition.equalChildSlab]
    rw [hqa, hqb, ha, hb]

private theorem slab_eq_of_right_cut_eq
    {tEnd : {t : ℝ // 0 < t}}
    (Q : TimePartition tEnd) {q q' : Fin Q.slabCount}
    (h : Q.cut q.succ = Q.cut q'.succ) : q = q' := by
  have hi : q.succ = q'.succ := Q.cut_strictMono.injective h
  apply Fin.ext
  have hv := congrArg Fin.val hi
  simpa only [Fin.val_succ] using Nat.succ.inj hv

private theorem right_cut_of_unchanged
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) {r : Fin P.slabCount}
    {q : Fin Q.slabCount} (h : Q.slab q = P.slab r) :
    Q.cut q.succ = P.cut r.succ := by
  change Set.Ioc (Q.cut q.castSucc) (Q.cut q.succ) =
    Set.Ioc (P.cut r.castSucc) (P.cut r.succ) at h
  exact ((Set.Ioc_eq_Ioc_iff
    (Or.inl (Q.cut_strictMono q.castSucc_lt_succ))).mp h).2

private theorem classify_old_right_cut
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split : Fin P.slabCount)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut split k))
    (q : Fin Q.slabCount) (s : Fin (P.slabCount + 1))
    (hs : Q.cut q.succ = P.cut s) (hs0 : s ≠ 0) :
    (∃ j : Fin (temporalSubdivisionCount k),
      Q.slab q = P.equalChildSlab split k j) ∨
    (∃ r : Fin P.slabCount, r ≠ split ∧ Q.slab q = P.slab r) := by
  obtain ⟨r, hr⟩ := Fin.exists_succ_eq_of_ne_zero hs0
  by_cases hrs : r = split
  · left
    let last : Fin (temporalSubdivisionCount k + 1) :=
      ⟨temporalSubdivisionCount k, Nat.lt_succ_self _⟩
    have hlast0 : last ≠ 0 := by
      apply Fin.ne_of_gt
      exact temporalSubdivisionCount_pos k
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hlast0
    obtain ⟨q', _, hqRight, hqSlab⟩ :=
      P.exists_actualEqualChildSlab_fixed Q k split hRange j
    have hright : Q.cut q.succ = Q.cut q'.succ := by
      rw [hs, ← hr, hrs, ← P.equalChildCut_last split k]
      change P.equalChildCut split k last = Q.cut q'.succ
      rw [← hj]
      exact hqRight.symm
    have hqq' := slab_eq_of_right_cut_eq Q hright
    exact ⟨j, hqq' ▸ hqSlab⟩
  · right
    obtain ⟨q', hqSlab⟩ :=
      P.exists_actualUnchangedSlab Q k split r hrs hRange
    have hright : Q.cut q.succ = Q.cut q'.succ := by
      rw [hs, ← hr]
      exact (right_cut_of_unchanged P Q hqSlab).symm
    have hqq' := slab_eq_of_right_cut_eq Q hright
    exact ⟨r, hrs, hqq' ▸ hqSlab⟩

/-- Every actual slab after an equal section is either one named child of
the split slab or one literally unchanged old slab. -/
theorem TimePartition.classify_actualEqualMSectionSlab
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (h : P.IsEqualMSectionStep Q k) :
    ∃ split : Fin P.slabCount,
      Set.range Q.cut =
        Set.range P.cut ∪ Set.range (P.equalChildCut split k) ∧
      ∀ q : Fin Q.slabCount,
        (∃ j : Fin (temporalSubdivisionCount k),
          Q.slab q = P.equalChildSlab split k j) ∨
        (∃ r : Fin P.slabCount, r ≠ split ∧ Q.slab q = P.slab r) := by
  obtain ⟨split, _, hRange⟩ := h
  refine ⟨split, hRange, ?_⟩
  intro q
  have hqpos : 0 < Q.cut q.succ := by
    rw [← Q.cut_zero]
    exact Q.cut_strictMono (Fin.lt_def.mpr (by
      simp only [Fin.val_succ]
      omega))
  have hmem : Q.cut q.succ ∈
      Set.range P.cut ∪ Set.range (P.equalChildCut split k) := by
    rw [← hRange]
    exact ⟨q.succ, rfl⟩
  rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs0 : s ≠ 0 := by
      intro hz
      have hzero : Q.cut q.succ = 0 := by
        rw [← hs, hz]
        exact P.cut_zero
      exact (ne_of_gt hqpos) hzero
    exact classify_old_right_cut P Q k split hRange q s hs.symm hs0
  · by_cases hs0 : s = 0
    · have hsOld : Q.cut q.succ = P.cut split.castSucc := by
        calc
          Q.cut q.succ = P.equalChildCut split k s := hs.symm
          _ = P.cut split.castSucc := by
            rw [hs0]
            exact P.equalChildCut_zero split k
      have hsOld0 : split.castSucc ≠ 0 := by
        intro hz
        have hzero : Q.cut q.succ = 0 := by
          rw [hsOld, hz]
          exact P.cut_zero
        exact (ne_of_gt hqpos) hzero
      exact classify_old_right_cut P Q k split hRange q
        split.castSucc hsOld hsOld0
    · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hs0
      obtain ⟨q', _, hqRight, hqSlab⟩ :=
        P.exists_actualEqualChildSlab_fixed Q k split hRange j
      have hright : Q.cut q.succ = Q.cut q'.succ := by
        rw [← hs, ← hj]
        exact hqRight.symm
      have hqq' := slab_eq_of_right_cut_eq Q hright
      exact Or.inl ⟨j, hqq' ▸ hqSlab⟩

/-- Every named equal child is contained in the old slab it subdivides. -/
theorem TimePartition.equalChildSlab_subset_parent
    {tEnd : {t : ℝ // 0 < t}}
    (P : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split : Fin P.slabCount)
    (j : Fin (temporalSubdivisionCount k)) :
    P.equalChildSlab split k j ⊆ P.slab split := by
  intro x hx
  change P.equalChildCut split k j.castSucc < x ∧
    x ≤ P.equalChildCut split k j.succ at hx
  change P.cut split.castSucc < x ∧ x ≤ P.cut split.succ
  have hleft : P.cut split.castSucc ≤
      P.equalChildCut split k j.castSucc := by
    rw [← P.equalChildCut_zero split k]
    exact (P.equalChildCut_strictMono split k).monotone
      (Fin.le_iff_val_le_val.mpr (by simp))
  have hright : P.equalChildCut split k j.succ ≤
      P.cut split.succ := by
    rw [← P.equalChildCut_last split k]
    exact (P.equalChildCut_strictMono split k).monotone (Fin.le_last _)
  exact ⟨lt_of_le_of_lt hleft hx.1, hx.2.trans hright⟩

/-- Each actual new slab has a unique containing parent slab of the old
partition, including children and untouched slabs. -/
theorem TimePartition.actualEqualMSectionSlab_uniqueParent
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (h : P.IsEqualMSectionStep Q k)
    (q : Fin Q.slabCount) :
    ∃! i : Fin P.slabCount, Q.slab q ⊆ P.slab i := by
  obtain ⟨split, _, hclass⟩ := P.classify_actualEqualMSectionSlab Q k h
  have hExists : ∃ i : Fin P.slabCount, Q.slab q ⊆ P.slab i := by
    rcases hclass q with ⟨j, hj⟩ | ⟨r, _, hr⟩
    · exact ⟨split, hj ▸ P.equalChildSlab_subset_parent k split j⟩
    · exact ⟨r, by rw [hr]⟩
  obtain ⟨i, hi⟩ := hExists
  refine ⟨i, hi, ?_⟩
  intro i' hi'
  by_contra hne
  obtain ⟨x, hx⟩ := Q.slab_nonempty q
  exact (P.slabs_disjoint i' i hne).le_bot ⟨hi' hx, hi hx⟩

/-- The exact time-geometric witness expected by a space-time temporal
refinement step; spatial inheritance is a separate condition. -/
theorem TimePartition.classify_actualEqualMSectionSlab_for_spaceTime
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (h : P.IsEqualMSectionStep Q k) :
    ∃ split : Fin P.slabCount,
      Set.range Q.cut =
        Set.range P.cut ∪ Set.range (P.equalChildCut split k) ∧
      ∀ q : Fin Q.slabCount,
        ∃ i : Fin P.slabCount,
          Q.slab q ⊆ P.slab i ∧
          (i = split →
            ∃ j : Fin (temporalSubdivisionCount k),
              Q.slab q = P.equalChildSlab split k j) ∧
          (i ≠ split → Q.slab q = P.slab i) := by
  obtain ⟨split, hRange, hclass⟩ := P.classify_actualEqualMSectionSlab Q k h
  refine ⟨split, hRange, ?_⟩
  intro q
  rcases hclass q with ⟨j, hj⟩ | ⟨r, hrs, hr⟩
  · refine ⟨split, ?_, ?_, ?_⟩
    · rw [hj]
      exact P.equalChildSlab_subset_parent k split j
    · intro _
      exact ⟨j, hj⟩
    · intro hne
      exact False.elim (hne rfl)
  · refine ⟨r, ?_, ?_, ?_⟩
    · rw [hr]
    · intro hEq
      exact False.elim (hrs hEq)
    · intro _
      exact hr

end SpaceTimeOptimality.Optimality
