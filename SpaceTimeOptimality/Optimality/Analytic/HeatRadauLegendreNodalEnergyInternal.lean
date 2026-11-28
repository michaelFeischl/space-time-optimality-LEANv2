module

public import SpaceTimeOptimality.Optimality.Analytic.HeatShiftedLegendreL2Internal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectSubdivisionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSelectedHighExactInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauWeightedPolySquareInternal

/-! Exact normalization of the selected unit Radau nodal polynomial and its
energy in the right-normalized shifted Legendre basis. -/

public section

open Polynomial MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem node_zero {k : ℕ} (r : Fin k → ℝ) (i : Fin k) :
    (heatRadauNodalPolynomialInternal r).eval (r i) = 0 := by
  have he : heatRadauNodalPolynomialInternal r = ∏ s, (X-C (r s)) := heatRadauNodalPolynomialInternal_eq_prod r
  rw [he,eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

private theorem reference_orthogonal (j : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ j) :
    (∫ t in (0:ℝ)..1, q.eval t * (heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)).eval t) = 0 := by
  let r := heatRightRadauScalarUnitNodes_internal j
  let W := heatRadauNodalPolynomialInternal r
  have hd : (q*W).natDegree ≤ 2*(j+2)-2 := by
    apply natDegree_mul_le.trans
    rw [show W.natDegree = j+2 from heatRadauNodalPolynomialInternal_natDegree r]
    omega
  have h := heatRightRadau_selected_unit_high_exact_internal j (q*W) hd
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  simp only [eval_mul] at h
  apply h.trans
  apply Finset.sum_eq_zero
  intro i _
  change _ * (_ * W.eval (r i)) = _
  rw [node_zero r i,mul_zero,mul_zero]

/-- Multiplying the actual monic unit Radau nodal polynomial by the top
shifted-Legendre coefficient gives the difference of consecutive normalized polynomials. -/
theorem heatRadauNodalPolynomial_legendre_internal (j : ℕ) :
    C (((j+2+(j+2)).choose (j+2) : ℕ) : ℝ) *
        heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j) =
      heatShiftedLegendreInternal (j+2) - heatShiftedLegendreInternal (j+1) := by
  let k := j+2
  let r := heatRightRadauScalarUnitNodes_internal j
  let W := heatRadauNodalPolynomialInternal r
  let L := heatShiftedLegendreInternal
  let c : ℝ := (k+k).choose k
  let D := L k - L (j+1) - C c * W
  have hW : W.natDegree = k := heatRadauNodalPolynomialInternal_natDegree r
  have hL (n) : (L n).natDegree = n := heatShiftedLegendreInternal_natDegree n
  have hD : D.natDegree ≤ j+1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    simp only [D,coeff_sub,coeff_C_mul]
    rw [coeff_eq_zero_of_natDegree_lt ((hL (j+1)).trans_lt hn),sub_zero]
    by_cases hnk : n=k
    · subst n
      rw [show (L k).coeff k = c from heatShiftedLegendreInternal_top k,
        show W.coeff k = 1 from hW ▸ (heatRadauNodalPolynomialInternal_monic r).coeff_natDegree,mul_one,sub_self]
    · have hgt : k<n := by dsimp [k] at *; omega
      rw [coeff_eq_zero_of_natDegree_lt ((hL k).trans_lt hgt),coeff_eq_zero_of_natDegree_lt (hW.trans_lt hgt),mul_zero,sub_self]
  have hend : W.eval 1 = 0 := by
    have h := node_zero r (Fin.last (j+1))
    have hlast : r (Fin.last (j+1)) = 1 := by simp [r,heatRightRadauScalarUnitNodes_internal]
    rw [hlast] at h
    exact h
  have hd1 : D.IsRoot 1 := by
    change D.eval 1 = 0
    simp only [D,L,eval_sub,eval_mul,eval_C,heatShiftedLegendreInternal_eval_one,hend,mul_zero,sub_self]
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr hd1)
  have hzero : D=0 := by
    by_contra hn
    have hqn : q ≠ 0 := by intro h; simp [h] at hq; exact hn hq
    have hqdeg : q.natDegree ≤ j := by
      rw [hq,natDegree_mul (X_sub_C_ne_zero 1) hqn,natDegree_X_sub_C] at hD
      omega
    have hO := reference_orthogonal j q hqdeg
    have h1 := heatShiftedLegendreInternal_orthogonal k q (by dsimp [k]; omega)
    have h2 := heatShiftedLegendreInternal_orthogonal (j+1) q (by omega)
    have hi (u v : ℝ[X]) : IntervalIntegrable (fun t : ℝ => u.eval t*v.eval t) volume 0 1 :=
      (u.continuous.mul v.continuous).intervalIntegrable ..
    have hD0 : (∫ t in (0:ℝ)..1, q.eval t * D.eval t) = 0 := by
      have hv (t : ℝ) : q.eval t*D.eval t =
          (q.eval t*(L k).eval t - q.eval t*(L (j+1)).eval t) - c*(q.eval t*W.eval t) := by
        simp only [D,eval_sub,eval_mul,eval_C]
        ring
      simp_rw [hv]
      rw [intervalIntegral.integral_sub ((hi q (L k)).sub (hi q (L (j+1)))) ((hi q W).const_mul c),
        intervalIntegral.integral_sub (hi q (L k)) (hi q (L (j+1))),intervalIntegral.integral_const_mul,h1,h2,hO,mul_zero,sub_self,sub_zero]
    have hp := heatRightRadauWeightedPolySquare_pos_internal q hqn
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one] at hp
    have hh (t : ℝ) : q.eval t*D.eval t = -((1-t)*(q.eval t)^2) := by
      rw [hq,eval_mul,eval_sub,eval_X,eval_C]
      ring
    simp_rw [hh] at hD0
    rw [intervalIntegral.integral_neg] at hD0
    linarith
  exact (sub_eq_zero.mp hzero).symm

/-- The squared energy of the selected monic nodal product after normalization
by the Legendre leading coefficient. -/
theorem heatRadauDefectUnitEnergy_legendre_internal (j : ℕ) :
    (((j+2+(j+2)).choose (j+2) : ℝ)^2) * heatRadauDefectUnitEnergyInternal j =
      1/(2*((j+2 : ℕ):ℝ)+1) + 1/(2*((j+1 : ℕ):ℝ)+1) := by
  let k := j+2
  let L := heatShiftedLegendreInternal
  let W := heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)
  let c : ℝ := (k+k).choose k
  have hW (t : ℝ) : c * W.eval t = (L k).eval t - (L (j+1)).eval t := by
    simpa only [eval_mul,eval_sub,eval_C] using congrArg (Polynomial.eval t) (heatRadauNodalPolynomial_legendre_internal j)
  have hval : heatRadauDefectUnitEnergyInternal j = ∫ t in (0:ℝ)..1, (W.eval t)^2 := heatRadauDefectUnitEnergyInternal_eq_integral j
  rw [hval,← intervalIntegral.integral_const_mul]
  have he (t : ℝ) : c^2 * (W.eval t)^2 = ((L k).eval t)^2 + ((L (j+1)).eval t)^2 -
      2*((L (j+1)).eval t*(L k).eval t) := by rw [← mul_pow,hW]; ring
  change (∫ t in (0:ℝ)..1,c^2*(W.eval t)^2) = _
  simp_rw [he]
  have hi (n) : IntervalIntegrable (fun t : ℝ => ((L n).eval t)^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) ..
  have hc : IntervalIntegrable (fun t : ℝ => 2*((L (j+1)).eval t*(L k).eval t)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) ..
  rw [intervalIntegral.integral_sub ((hi k).add (hi (j+1))) hc,intervalIntegral.integral_add (hi k) (hi (j+1)),
    intervalIntegral.integral_const_mul, heatShiftedLegendreInternal_orthogonal k (L (j+1))
      (by rw [heatShiftedLegendreInternal_natDegree]; dsimp [k]; omega), mul_zero,sub_zero,
    heatShiftedLegendreInternal_norm_sq,heatShiftedLegendreInternal_norm_sq]

end SpaceTimeOptimality.Optimality
