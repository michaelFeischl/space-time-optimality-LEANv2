module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunTranslateInternal

/-! Uniform correction on a consecutive short segment of the actual partition.
Forward grading supplies the taper length whenever a following long slab exists;
a shorter terminal segment uses the constant extension from its left endpoint. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Every nonempty consecutive short segment whose existing right neighbor is
long admits the source endpoint correction. A terminal right endpoint is free.
No lower bound on the segment's physical duration is assumed. -/
theorem TimePartition.spectralShortSegment_correction_internal
    {T : {t : ℝ // 0 < t}} (I : TimePartition T)
    (Cg : {c : ℝ // 1 ≤ c}) (hgrad : I.IsForwardGraded Cg)
    {eig : ℝ} (heig : 0 < eig) (l n : ℕ) (hn : 0 < n)
    (hln : l + n ≤ I.slabCount)
    (hshort : ∀ i : Fin n,
      eig * I.slabLength ⟨l + i.val, by omega⟩ ≤ 1)
    (hright : ∀ h : l + n < I.slabCount,
      1 ≤ eig * I.slabLength ⟨l + n, h⟩)
    (a b : ℝ) :
    let cut : Fin (n+1) → ℝ := fun i => I.cut ⟨l + i.val, by omega⟩
    ∃ (v : Fin (n+1) → ℝ) (P : Fin n → ℝ[X]),
      v 0 = a ∧ (l + n < I.slabCount → v (Fin.last n) = b) ∧
      (∀ i, (P i).natDegree ≤ 1 ∧
        (P i).eval (cut i.castSucc) = v i.castSucc ∧
        (P i).eval (cut i.succ) = v i.succ) ∧
      (∑ i, (eig*(∫ t in cut i.castSucc..cut i.succ, ((P i).eval t)^2) +
        eig⁻¹*(∫ t in cut i.castSucc..cut i.succ,
          ((P i).derivative.eval t)^2))) ≤ 4*(1+Cg.val^2)*(a^2+b^2) := by
  intro cut
  have hc : StrictMono cut := by
    intro i j hij
    apply I.cut_strictMono
    change l + i.val < l + j.val
    exact Nat.add_lt_add_left hij l
  have hs (i : Fin n) : cut i.succ - cut i.castSucc ≤ eig⁻¹ := by
    have h := hshort i
    have heq : I.slabLength ⟨l + i.val, by omega⟩ = cut i.succ - cut i.castSucc := by
      rfl
    rw [heq] at h
    simpa only [mul_one] using (le_inv_mul_iff₀ heig).mpr h
  by_cases hlength : (Cg.val*eig)⁻¹ ≤ cut (Fin.last n)-cut 0
  · obtain ⟨v, P, hv0, hv1, hend, hE⟩ :=
      heatSpectralShortRun_physicalEndpoints_internal hn cut hc heig Cg.property hlength hs a b
    exact ⟨v, P, hv0, fun _ => hv1, hend, hE⟩
  · have hterminal : l + n = I.slabCount := by
      by_contra hne
      have hnext : l + n < I.slabCount := by omega
      let i : Fin I.slabCount := ⟨l+n-1, by omega⟩
      let j : Fin I.slabCount := ⟨l+n, hnext⟩
      have hij : I.successor i = some j := by
        have hi : i.val+1 = l+n := by dsimp [i]; omega
        simp only [TimePartition.successor, hi, dite_eq_left hnext]
        rfl
      have hleft : (⟨l, by omega⟩ : Fin (I.slabCount+1)) ≤ i.castSucc := by
        change l ≤ l+n-1
        omega
      have hbound := I.spectral_run_length_lower_internal Cg hgrad heig i j hij
        (hright hnext) ⟨l, by omega⟩ hleft
      have hlast : I.cut i.succ = cut (Fin.last n) := by
        apply congrArg I.cut
        apply Fin.ext
        dsimp [i]
        omega
      have hfirst : I.cut ⟨l, by omega⟩ = cut 0 := by rfl
      rw [hlast, hfirst] at hbound
      exact hlength hbound
    have hsmall : eig*(cut (Fin.last n)-cut 0) ≤ 1 := by
      have hinv : (Cg.val*eig)⁻¹ ≤ eig⁻¹ :=
        inv_anti₀ heig (le_mul_of_one_le_left heig.le Cg.property)
      have h := mul_le_mul_of_nonneg_left ((not_le.mp hlength).le.trans hinv) heig.le
      simpa only [mul_inv_cancel₀ heig.ne'] using h
    refine ⟨fun _ => a, fun _ => C a, rfl, ?_, ?_, ?_⟩
    · intro h
      omega
    · intro i
      simp only [natDegree_C, zero_le, eval_C, and_self]
    · have ht := (Fin.sum_univ_succ cut).symm.trans (Fin.sum_univ_castSucc cut)
      have hsum : (∑ i : Fin n, (cut i.succ - cut i.castSucc)) = cut (Fin.last n)-cut 0 := by
        rw [Finset.sum_sub_distrib]
        linarith only [ht]
      simp only [eval_C, derivative_C, eval_zero, zero_pow (by decide : 2 ≠ 0),
        intervalIntegral.integral_const, smul_eq_mul, mul_zero, add_zero]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
      calc
        eig*(cut (Fin.last n)-cut 0)*a^2 ≤ a^2 := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall (sq_nonneg a)
        _ ≤ 4*(1+Cg.val^2)*(a^2+b^2) := by
          nlinarith only [sq_nonneg a, sq_nonneg b, sq_nonneg Cg.val,
            mul_nonneg (sq_nonneg Cg.val) (sq_nonneg a),
            mul_nonneg (sq_nonneg Cg.val) (sq_nonneg b)]

end SpaceTimeOptimality.Optimality
