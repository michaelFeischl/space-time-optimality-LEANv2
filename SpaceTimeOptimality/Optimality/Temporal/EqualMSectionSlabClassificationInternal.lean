module

public import SpaceTimeOptimality.Optimality.Temporal.EqualChildStepIndex
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs

public section

namespace SpaceTimeOptimality.Optimality

/-- A physical slab of an ordered time partition has a unique index. -/
theorem TimePartition.slab_injective
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd) :
    Function.Injective P.slab := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := P.slab_nonempty i
  exact (P.slabs_disjoint i j hne).le_bot ⟨hx, hij ▸ hx⟩

private theorem no_cut_between_unchanged
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split r : Fin P.slabCount) (hrs : r ≠ split)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut split k))
    (x : Fin (Q.slabCount + 1))
    (hlo : P.cut r.castSucc < Q.cut x)
    (hhi : Q.cut x < P.cut r.succ) : False := by
  have hx : Q.cut x ∈ Set.range P.cut ∪
      Set.range (P.equalChildCut split k) := by
    rw [← hRange]
    exact ⟨x, rfl⟩
  rcases hx with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs] at hlo hhi
    have h₁ : r.castSucc < s := P.cut_strictMono.lt_iff_lt.mp hlo
    have h₂ : s < r.succ := P.cut_strictMono.lt_iff_lt.mp hhi
    have h₁' : r.val < s.val := h₁
    have h₂' : s.val < r.val + 1 := by
      have h₂'' : s.val < (r.succ).val := h₂
      simpa only [Fin.val_succ] using h₂''
    omega
  · rw [← hs] at hlo hhi
    have hleft : P.cut split.castSucc ≤ P.equalChildCut split k s := by
      rw [← P.equalChildCut_zero split k]
      exact (P.equalChildCut_strictMono split k).monotone
        (Fin.le_iff_val_le_val.mpr (by simp))
    have hright : P.equalChildCut split k s ≤ P.cut split.succ := by
      rw [← P.equalChildCut_last split k]
      exact (P.equalChildCut_strictMono split k).monotone (Fin.le_last s)
    have hne : r.val ≠ split.val := by
      intro h
      exact hrs (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx : r.succ ≤ split.castSucc :=
        Fin.le_iff_val_le_val.mpr (by simpa [Fin.val_succ] using Nat.succ_le_of_lt hlt)
      have hbound := (P.cut_strictMono.monotone hidx).trans hleft
      exact (not_lt_of_ge hbound) hhi
    · have hidx : split.succ ≤ r.castSucc :=
        Fin.le_iff_val_le_val.mpr (by simpa [Fin.val_succ] using Nat.succ_le_of_lt hgt)
      have hbound := hright.trans (P.cut_strictMono.monotone hidx)
      exact (not_lt_of_ge hbound) hlo

/-- Every untouched old slab is exactly one actual slab after an equal
subdivision, with its spatial slot available for literal inheritance. -/
theorem TimePartition.exists_actualUnchangedSlab
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split r : Fin P.slabCount) (hrs : r ≠ split)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut split k)) :
    ∃ q : Fin Q.slabCount, Q.slab q = P.slab r := by
  have hloMem : P.cut r.castSucc ∈ Set.range Q.cut := by
    rw [hRange]
    exact Or.inl ⟨r.castSucc, rfl⟩
  have hhiMem : P.cut r.succ ∈ Set.range Q.cut := by
    rw [hRange]
    exact Or.inl ⟨r.succ, rfl⟩
  obtain ⟨a, ha⟩ := hloMem
  obtain ⟨b, hb⟩ := hhiMem
  have hab : a < b := by
    apply (Q.cut_strictMono.lt_iff_lt).mp
    rw [ha, hb]
    exact P.cut_strictMono r.castSucc_lt_succ
  have habSucc : b.val = a.val + 1 := by
    by_contra hneq
    have hgap : a.val + 1 < b.val := by omega
    let c : Fin (Q.slabCount + 1) := ⟨a.val + 1, by omega⟩
    have hac : a < c := Fin.lt_def.mpr (by dsimp [c]; omega)
    have hcb : c < b := Fin.lt_def.mpr (by dsimp [c]; omega)
    exact no_cut_between_unchanged P Q k split r hrs hRange c
      (by rw [← ha]; exact Q.cut_strictMono hac)
      (by rw [← hb]; exact Q.cut_strictMono hcb)
  let q : Fin Q.slabCount := ⟨a.val, by omega⟩
  have hqa : q.castSucc = a := Fin.ext (by rfl)
  have hqb : q.succ = b := Fin.ext (by simpa [q, Fin.val_succ] using habSucc.symm)
  refine ⟨q, ?_⟩
  simp only [TimePartition.slab]
  rw [hqa, hqb, ha, hb]

/-- The actual index of each untouched old slab is unique. -/
theorem TimePartition.existsUnique_actualUnchangedSlab
    {tEnd : {t : ℝ // 0 < t}}
    (P Q : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (split r : Fin P.slabCount) (hrs : r ≠ split)
    (hRange : Set.range Q.cut =
      Set.range P.cut ∪ Set.range (P.equalChildCut split k)) :
    ∃! q : Fin Q.slabCount, Q.slab q = P.slab r := by
  obtain ⟨q, hq⟩ := P.exists_actualUnchangedSlab Q k split r hrs hRange
  refine ⟨q, hq, ?_⟩
  intro q' hq'
  exact Q.slab_injective (hq'.trans hq.symm)

end SpaceTimeOptimality.Optimality
