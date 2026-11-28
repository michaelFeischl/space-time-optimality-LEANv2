module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunClassificationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunPhysicalSegmentInternal

/-! Actual maximal short-run classification supplies every geometric premise
of the uniform physical endpoint construction. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Starting from any actual short slab, construct its maximal run and an
endpoint correction on that run. The proof derives the run and, whenever needed,
the duration lower bound; neither is supplied by the caller. -/
theorem TimePartition.spectralMaximalShortRun_correction_internal
    {T : {t : ℝ // 0 < t}} (I : TimePartition T)
    (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg)
    {eig : ℝ} (heig : 0 < eig) (i : Fin I.slabCount)
    (hi : eig * I.slabLength i < 1) (a b : ℝ) :
    ∃ (l n : ℕ) (hn : 0 < n) (hln : l+n ≤ I.slabCount),
      l ≤ i.val ∧ i.val < l+n ∧
      (∀ j : Fin I.slabCount, l ≤ j.val → j.val < l+n → eig*I.slabLength j < 1) ∧
      (∀ j : Fin I.slabCount, j.val+1 = l → 1 ≤ eig*I.slabLength j) ∧
      (∀ j : Fin I.slabCount, j.val = l+n → 1 ≤ eig*I.slabLength j) ∧
      let cut : Fin (n+1) → ℝ := fun q => I.cut ⟨l + q.val, by omega⟩
      ∃ (v : Fin (n+1) → ℝ) (P : Fin n → ℝ[X]),
        v 0 = a ∧ (l+n < I.slabCount → v (Fin.last n) = b) ∧
        (∀ q, (P q).natDegree ≤ 1 ∧
          (P q).eval (cut q.castSucc) = v q.castSucc ∧
          (P q).eval (cut q.succ) = v q.succ) ∧
        (∑ q, (eig*(∫ t in cut q.castSucc..cut q.succ, ((P q).eval t)^2) +
          eig⁻¹*(∫ t in cut q.castSucc..cut q.succ,
            ((P q).derivative.eval t)^2))) ≤ 4*(1+Cg.val^2)*(a^2+b^2) := by
  obtain ⟨⟨l, r⟩, ⟨hli, hir, hrn, hall, hprev, hnext⟩, _⟩ :=
    I.existsUnique_maximalShortRun_internal eig i hi
  let n := r-l
  have hn : 0 < n := by dsimp [n]; omega
  have hsum : l+n = r := by dsimp [n]; omega
  have hln : l+n ≤ I.slabCount := by omega
  refine ⟨l, n, hn, hln, hli, by omega, ?_, hprev, ?_, ?_⟩
  · intro j hlj hjr
    exact hall j hlj (by omega)
  · intro j hj
    exact hnext j (hj.trans hsum)
  · apply I.spectralShortSegment_correction_internal Cg hgrad heig l n hn hln
    · intro q
      exact (hall ⟨l+q.val, by omega⟩
        (by change l ≤ l+q.val; omega) (by change l+q.val < r; omega)).le
    · intro h
      exact hnext ⟨l+n, h⟩ hsum

end SpaceTimeOptimality.Optimality
