module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Unit-interval shifted Legendre polynomials normalized at the right endpoint.
The physical Radau stability constant uses their moments and squared energies. -/

public section

open Polynomial MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Shifted Legendre polynomial with positive leading coefficient and value one on the right. -/
@[expose] noncomputable def heatShiftedLegendreInternal (n : ℕ) : ℝ[X] :=
  C ((-1 : ℝ)^n) * (shiftedLegendre n).map (Int.castRingHom ℝ)

private theorem sign_square (n : ℕ) : ((-1 : ℝ)^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem heatShiftedLegendreInternal_top (n : ℕ) :
    (heatShiftedLegendreInternal n).coeff n = ((n+n).choose n : ℝ) := by
  simp only [heatShiftedLegendreInternal,coeff_C_mul,coeff_map,coeff_shiftedLegendre,Nat.choose_self,Nat.cast_one,mul_one,
    Int.coe_castRingHom,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  rw [← mul_assoc,← sq,sign_square,one_mul]

theorem heatShiftedLegendreInternal_natDegree (n : ℕ) : (heatShiftedLegendreInternal n).natDegree = n := by
  apply le_antisymm
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_map_le.trans_eq (natDegree_shiftedLegendre n)))
  · apply le_natDegree_of_ne_zero
    rw [heatShiftedLegendreInternal_top]
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n n)).ne'

theorem heatShiftedLegendreInternal_eval_one (n : ℕ) : (heatShiftedLegendreInternal n).eval 1 = 1 := by
  have hz : (shiftedLegendre n).aeval (0 : ℝ) = 1 := by
    rw [aeval_def,eval₂_at_zero,coeff_shiftedLegendre]
    simp
  have h1 := shiftedLegendre_eval_symm n (1 : ℝ)
  rw [sub_self,hz,mul_one] at h1
  simp only [heatShiftedLegendreInternal,eval_mul,eval_C,eval_map]
  change (-1 : ℝ)^n * (shiftedLegendre n).aeval 1 = 1
  rw [h1,← sq,sign_square]

private noncomputable def rod (n : ℕ) : ℝ[X] := X^n * (1-X)^n

private theorem boundary (n j : ℕ) (hj : j<n) :
    (derivative^[j] (rod n)).eval 0 = 0 ∧ (derivative^[j] (rod n)).eval 1 = 0 := by
  have hn : n-j ≠ 0 := by omega
  obtain ⟨a,ha⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j
    (show (X : ℝ[X])^n ∣ rod n from dvd_mul_right _ _)
  obtain ⟨b,hb⟩ := pow_sub_dvd_iterate_derivative_of_pow_dvd j
    (show (1-(X : ℝ[X]))^n ∣ rod n from dvd_mul_left _ _)
  exact ⟨by rw [ha]; simp [hn],by rw [hb]; simp [hn]⟩

private theorem parts (n j : ℕ) (h : j ≤ n) (q : ℝ[X]) :
    (∫ t in (0 : ℝ)..1, q.eval t * (derivative^[j] (rod n)).eval t) =
      (-1 : ℝ)^j * ∫ t in (0 : ℝ)..1, (derivative^[j] q).eval t * (rod n).eval t := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    let W := derivative^[j] (rod n)
    have h0 := boundary n j (by omega)
    have hc (a : ℝ[X]) : Continuous (fun t : ℝ => a.eval t) := continuous_iff_continuousAt.mpr (fun t => (a.hasDerivAt t).continuousAt)
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (fun t _ => q.hasDerivAt t) (fun t _ => W.hasDerivAt t)
      ((hc q.derivative).intervalIntegrable ..) ((hc W.derivative).intervalIntegrable ..)
    rw [Function.iterate_succ_apply' _ j (rod n)]
    change (∫ t in (0 : ℝ)..1, q.eval t * W.derivative.eval t) = _
    rw [hi,show W.eval 0 = 0 from h0.1,show W.eval 1 = 0 from h0.2,mul_zero,mul_zero,sub_zero,zero_sub,
      ih (by omega) q.derivative,Function.iterate_succ_apply,pow_succ]
    ring

/-- Rodrigues' identity under the physical unit-interval integral, with every
boundary contribution eliminated at both endpoints. -/
theorem heatShiftedLegendreInternal_moment (n : ℕ) (q : ℝ[X]) :
    (n.factorial : ℝ) * (∫ t in (0 : ℝ)..1, q.eval t * (heatShiftedLegendreInternal n).eval t) =
      ∫ t in (0 : ℝ)..1, (derivative^[n] q).eval t * (t^n*(1-t)^n) := by
  let S := (shiftedLegendre n).map (Int.castRingHom ℝ)
  have hr : derivative^[n] (rod n) = C (n.factorial : ℝ) * S := by
    have he := congrArg (fun x : ℤ[X] => x.map (Int.castRingHom ℝ)) (factorial_mul_shiftedLegendre_eq n).symm
    simpa only [rod,S,← iterate_derivative_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_one,map_X,Polynomial.map_natCast,C_eq_natCast] using he
  have h := parts n n le_rfl q
  rw [hr] at h
  simp only [eval_mul,eval_C,rod,eval_pow,eval_X,eval_sub,eval_one] at h
  have he (t : ℝ) : q.eval t * ((n.factorial : ℝ) * S.eval t) = n.factorial * (q.eval t * S.eval t) := by ring
  simp_rw [he] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [heatShiftedLegendreInternal,eval_mul,eval_C]
  change _ * (∫ t in (0 : ℝ)..1, q.eval t * ((-1)^n * S.eval t)) = _
  simp_rw [show ∀ t : ℝ, q.eval t * ((-1)^n * S.eval t) = (-1)^n * (q.eval t * S.eval t) by intro t; ring]
  rw [intervalIntegral.integral_const_mul,mul_left_comm,h,← mul_assoc,← sq,sign_square,one_mul]

theorem heatShiftedLegendreInternal_orthogonal (n : ℕ) (q : ℝ[X]) (hq : q.natDegree < n) :
    (∫ t in (0 : ℝ)..1, q.eval t * (heatShiftedLegendreInternal n).eval t) = 0 := by
  have h := heatShiftedLegendreInternal_moment n q
  rw [iterate_derivative_eq_zero hq] at h
  simp only [eval_zero,zero_mul,intervalIntegral.integral_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private theorem beta_moment (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, t^a * (1-t)^b) =
      (a.factorial : ℝ) * b.factorial / (a+b+1).factorial := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.add_zero,integral_pow,
      one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    field_simp
    norm_num
  | succ b ih =>
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (1-t)^(b+1)) (-((b+1 : ℝ)*(1-x)^b)) x := by
      have hbase : HasDerivAt (fun t : ℝ => 1-t) (-1) x := (hasDerivAt_id x).const_sub 1
      simpa only [Function.comp_def,Nat.cast_add_one,Nat.add_sub_cancel,mul_neg_one] using
        (hasDerivAt_pow (b+1) (1-x)).comp x hbase
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (fun t _ => hd t) (fun t _ => hasDerivAt_pow (a+1) t)
      (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)
    have hl (t : ℝ) : (1-t)^(b+1) * ((a+1 : ℕ) * t^(a+1-1)) = (a+1 : ℝ) * (t^a * (1-t)^(b+1)) := by
      simp only [Nat.cast_add_one,Nat.add_sub_cancel]
      ring
    have hr (t : ℝ) : -((b+1 : ℝ)*(1-t)^b) * t^(a+1) = (-(b+1 : ℝ)) * (t^(a+1)*(1-t)^b) := by ring
    simp_rw [hl,hr] at h
    simp only [intervalIntegral.integral_const_mul,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul,
      sub_zero,one_pow,one_mul,sub_neg_eq_add,neg_mul,zero_add,intervalIntegral.integral_neg,neg_neg] at h
    rw [ih (a+1)] at h
    simp only [Nat.factorial_succ a,Nat.factorial_succ b,Nat.cast_mul,Nat.cast_add_one] at h ⊢
    rw [show a+1+b+1=a+(b+1)+1 by omega] at h
    apply (eq_div_iff (by positivity)).mpr
    field_simp at h
    nlinarith

private theorem top_derivative (n : ℕ) :
    derivative^[n] (heatShiftedLegendreInternal n) = C ((n.factorial : ℝ) * ((n+n).choose n : ℝ)) := by
  ext i
  cases i with
  | zero =>
    simp only [coeff_iterate_derivative,Nat.zero_add,Nat.descFactorial_self,nsmul_eq_mul,heatShiftedLegendreInternal_top,coeff_C_zero]
  | succ j =>
    have hlt : (heatShiftedLegendreInternal n).natDegree < (j+1)+n := by rw [heatShiftedLegendreInternal_natDegree]; omega
    rw [coeff_iterate_derivative,coeff_eq_zero_of_natDegree_lt hlt,nsmul_zero,coeff_C_succ]

/-- The right-normalized shifted Legendre polynomial has squared physical
L² energy exactly 1/(2n+1) on the reference unit interval. -/
theorem heatShiftedLegendreInternal_norm_sq (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ((heatShiftedLegendreInternal n).eval t)^2) = 1/(2*(n:ℝ)+1) := by
  have h := heatShiftedLegendreInternal_moment n (heatShiftedLegendreInternal n)
  rw [top_derivative] at h
  simp only [eval_C,intervalIntegral.integral_const_mul] at h
  rw [beta_moment] at h
  simp_rw [← sq] at h
  have hc : ((n+n).choose n : ℝ) * (n.factorial : ℝ) * n.factorial = (n+n).factorial :=
    by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,Nat.cast_add] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn2 : ((n+n).factorial : ℝ) ≠ 0 := by positivity
  field_simp at h
  apply (eq_div_iff (by positivity)).mpr
  have ht : ((2*(n:ℝ)+1) * (∫ t in (0 : ℝ)..1, ((heatShiftedLegendreInternal n).eval t)^2)) *
      ((n.factorial : ℝ) * ((n+n).factorial : ℝ)) =
      (1 : ℝ) * ((n.factorial : ℝ) * ((n+n).factorial : ℝ)) := by
    nlinarith [congrArg (fun x : ℝ => (n.factorial : ℝ) * x) hc]
  rw [mul_comm]
  exact mul_right_cancel₀ (mul_ne_zero hn hn2) ht

end SpaceTimeOptimality.Optimality
