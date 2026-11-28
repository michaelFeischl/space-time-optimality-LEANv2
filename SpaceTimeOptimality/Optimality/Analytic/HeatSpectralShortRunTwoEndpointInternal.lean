module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunEndpointInternal

/-! The two endpoint corrections on a short run, uniformly in the slab count and eigenvalue. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem integral_square_combination_le (P Q : ℝ[X]) (a b l r : ℝ)
    (hlr : l ≤ r) :
    (∫ t in l..r, ((a • P + b • Q).eval t)^2) ≤
      2*a^2*(∫ t in l..r, (P.eval t)^2) +
        2*b^2*(∫ t in l..r, (Q.eval t)^2) := by
  have hP : IntervalIntegrable (fun t => 2*a^2*(P.eval t)^2) volume l r :=
    (((P.continuous.pow 2).const_mul (2*a^2)).intervalIntegrable ..)
  have hQ : IntervalIntegrable (fun t => 2*b^2*(Q.eval t)^2) volume l r :=
    (((Q.continuous.pow 2).const_mul (2*b^2)).intervalIntegrable ..)
  have h := intervalIntegral.integral_mono_on (μ := volume) hlr
    (((a • P + b • Q).continuous.pow 2).intervalIntegrable ..)
    (hP.add hQ)
    (fun t _ => show ((a • P + b • Q).eval t)^2 ≤
        2*a^2*(P.eval t)^2 + 2*b^2*(Q.eval t)^2 by
      simp only [eval_add, eval_smul, smul_eq_mul]
      nlinarith only [sq_nonneg (a*P.eval t-b*Q.eval t)])
  rw [intervalIntegral.integral_add hP hQ,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  exact h

/-- Prescribed discrepancies at both endpoints of a short run can be joined
by continuous piecewise affine polynomials at a cost independent of the
eigenvalue and number of slabs. The run-length condition is supplied by the
forward grading when the run has a following long interval. -/
theorem heatSpectralShortRun_twoEndpoint_internal
    {T : {t : ℝ // 0 < t}} (I : TimePartition T)
    {eig Cg : ℝ} (heig : 0 < eig) (hCg : 1 ≤ Cg)
    (hT : (Cg*eig)⁻¹ ≤ T.val)
    (hshort : ∀ i : Fin I.slabCount,
      I.cut i.succ-I.cut i.castSucc ≤ eig⁻¹) (a b : ℝ) :
    ∃ (v : Fin (I.slabCount+1) → ℝ) (P : Fin I.slabCount → ℝ[X]),
      v 0 = a ∧ v (Fin.last I.slabCount) = b ∧
      (∀ i, (P i).natDegree ≤ 1 ∧
        (P i).eval (I.cut i.castSucc) = v i.castSucc ∧
        (P i).eval (I.cut i.succ) = v i.succ) ∧
      (∑ i, (eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((P i).eval t)^2) +
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ,
          ((P i).derivative.eval t)^2))) ≤ 4*(1+Cg^2)*(a^2+b^2) := by
  obtain ⟨vL, L, hL0, hL1, hLend, hLE⟩ :=
    heatSpectralShortRun_leftTaper_internal I heig hCg hT hshort
  obtain ⟨vR, R, hR0, hR1, hRend, hRE⟩ :=
    heatSpectralShortRun_rightTaper_internal I heig hCg hT hshort
  refine ⟨fun i => a*vL i+b*vR i, fun i => a • L i+b • R i, ?_, ?_, ?_, ?_⟩
  · simp only [hL0, hR0, mul_one, mul_zero, add_zero]
  · simp only [hL1, hR1, mul_one, mul_zero, zero_add]
  · intro i
    refine ⟨natDegree_add_le_of_degree_le
      ((natDegree_smul_le a (L i)).trans (hLend i).1)
      ((natDegree_smul_le b (R i)).trans (hRend i).1), ?_, ?_⟩
    · simp only [eval_add, eval_smul, smul_eq_mul, (hLend i).2.1, (hRend i).2.1]
    · simp only [eval_add, eval_smul, smul_eq_mul, (hLend i).2.2, (hRend i).2.2]
  · let energy := fun (P : ℝ[X]) (i : Fin I.slabCount) =>
      eig*(∫ t in I.cut i.castSucc..I.cut i.succ, (P.eval t)^2) +
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, (P.derivative.eval t)^2)
    have he (i : Fin I.slabCount) :
        energy (a • L i+b • R i) i ≤ 2*a^2*energy (L i) i+2*b^2*energy (R i) i := by
      have hi := (I.cut_strictMono i.castSucc_lt_succ).le
      have hm := integral_square_combination_le (L i) (R i) a b _ _ hi
      have hd := integral_square_combination_le (L i).derivative (R i).derivative a b _ _ hi
      dsimp only [energy]
      rw [derivative_add, derivative_smul, derivative_smul]
      exact (add_le_add (mul_le_mul_of_nonneg_left hm heig.le)
        (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr heig.le))).trans_eq (by ring)
    change (∑ i, energy (a • L i+b • R i) i) ≤ _
    calc
      _ ≤ ∑ i, (2*a^2*energy (L i) i+2*b^2*energy (R i) i) :=
        Finset.sum_le_sum (fun i _ => he i)
      _ = 2*a^2*(∑ i, energy (L i) i)+2*b^2*(∑ i, energy (R i) i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2*a^2*(2*(1+Cg^2))+2*b^2*(2*(1+Cg^2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hLE (by positivity))
          (mul_le_mul_of_nonneg_left hRE (by positivity))
      _ = _ := by ring

end SpaceTimeOptimality.Optimality
