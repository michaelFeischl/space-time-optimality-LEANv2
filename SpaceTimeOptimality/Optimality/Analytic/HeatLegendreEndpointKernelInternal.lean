module

public import SpaceTimeOptimality.Optimality.Analytic.HeatShiftedLegendreL2Internal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauAffineDegreeExactInternal

/-! Endpoint evaluation on physical polynomial spaces through the shifted
Legendre reproducing kernel. -/

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Right-endpoint kernel on the unit interval, obtained by summing the
orthogonal Legendre modes with their reciprocal squared norms. -/
@[expose] noncomputable def heatLegendreUnitEndpointKernelInternal : ℕ → ℝ[X]
  | 0 => 1
  | k+1 => heatLegendreUnitEndpointKernelInternal k + C (2*((k+1:ℕ):ℝ)+1) * heatShiftedLegendreInternal (k+1)

theorem heatLegendreUnitEndpointKernelInternal_degree (k : ℕ) : (heatLegendreUnitEndpointKernelInternal k).natDegree ≤ k := by
  induction k with
  | zero => simp [heatLegendreUnitEndpointKernelInternal]
  | succ k ih =>
    exact (natDegree_add_le _ _).trans (max_le (ih.trans (Nat.le_succ k)) ((natDegree_C_mul_le _ _).trans_eq (heatShiftedLegendreInternal_natDegree _)))

theorem heatLegendreUnitEndpointKernelInternal_eval_one (k : ℕ) :
    (heatLegendreUnitEndpointKernelInternal k).eval 1 = ((k:ℝ)+1)^2 := by
  induction k with
  | zero => simp [heatLegendreUnitEndpointKernelInternal]
  | succ k ih =>
    simp only [heatLegendreUnitEndpointKernelInternal,eval_add,eval_mul,eval_C,heatShiftedLegendreInternal_eval_one,ih,Nat.cast_add_one]
    ring

private noncomputable def unitPair (p q : ℝ[X]) : ℝ := ∫ t in (0:ℝ)..1, p.eval t * q.eval t

private theorem pair_comm (p q : ℝ[X]) : unitPair p q = unitPair q p :=
  intervalIntegral.integral_congr (fun _ _ => mul_comm _ _)

private theorem pair_add (p q r : ℝ[X]) : unitPair (p+q) r = unitPair p r + unitPair q r := by
  simp only [unitPair,eval_add,add_mul]
  exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)

private theorem pair_smul (a : ℝ) (p q : ℝ[X]) : unitPair (C a*p) q = a*unitPair p q := by
  simp only [unitPair,eval_mul,eval_C,mul_assoc,intervalIntegral.integral_const_mul]

private theorem pair_norm (k : ℕ) : unitPair (heatShiftedLegendreInternal k) (heatShiftedLegendreInternal k) = 1/(2*(k:ℝ)+1) := by
  simpa only [unitPair,← sq] using heatShiftedLegendreInternal_norm_sq k

/-- The unit kernel represents endpoint evaluation on the full degree-k space. -/
theorem heatLegendreUnitEndpointKernelInternal_reproduces (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (∫ t in (0:ℝ)..1, (heatLegendreUnitEndpointKernelInternal k).eval t * q.eval t) = q.eval 1 := by
  change unitPair (heatLegendreUnitEndpointKernelInternal k) q = _
  induction k generalizing q with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq)]
    simp [unitPair,heatLegendreUnitEndpointKernelInternal]
  | succ k ih =>
    let n := k+1
    let L := heatShiftedLegendreInternal n
    let K := heatLegendreUnitEndpointKernelInternal k
    let c := q.coeff n / ((n+n).choose n:ℝ)
    let r := q-C c*L
    have htop : ((n+n).choose n:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right n n)).ne'
    have hr : r.natDegree < n := by
      have hle : r.natDegree ≤ n := (natDegree_sub_le _ _).trans
        (max_le hq ((natDegree_C_mul_le _ _).trans_eq (heatShiftedLegendreInternal_natDegree _)))
      apply lt_of_le_of_ne hle
      intro he
      have hz : r.coeff n = 0 := by
        simp only [r,coeff_sub,coeff_C_mul,L,heatShiftedLegendreInternal_top,c,div_mul_cancel₀ _ htop,sub_self]
      by_cases h : r=0
      · simp [h,n] at he
      · exact (leadingCoeff_ne_zero.mpr h) ((coeff_natDegree (p := r)) ▸ (he ▸ hz : r.coeff r.natDegree = 0))
    have hq' : r+C c*L=q := sub_add_cancel _ _
    have hrK := ih r (Nat.lt_succ_iff.mp hr)
    have hKL : unitPair K L=0 := heatShiftedLegendreInternal_orthogonal n K (Nat.lt_succ_of_le (heatLegendreUnitEndpointKernelInternal_degree k))
    have hrL : unitPair r L=0 := heatShiftedLegendreInternal_orthogonal n r hr
    have hweight : 2*(n:ℝ)+1 ≠ 0 := by positivity
    change unitPair (K+C (2*(n:ℝ)+1)*L) q = q.eval 1
    rw [← hq',pair_add,pair_smul,pair_comm K _,pair_add,pair_smul,pair_comm r K,hrK,pair_comm L K,hKL,
      pair_comm L _,pair_add,pair_smul,hrL,pair_norm,eval_add,eval_mul,eval_C,heatShiftedLegendreInternal_eval_one]
    field_simp
    ring

/-- The physical reproducing kernel includes the reciprocal interval length. -/
@[expose] noncomputable def heatLegendreEndpointKernelInternal (a b : ℝ) (k : ℕ) : ℝ[X] :=
  C (1/(b-a)) * (heatLegendreUnitEndpointKernelInternal k).comp (C (1/(b-a))*X + C (-a/(b-a)))

private theorem pullback (a b : ℝ) (hab : a<b) (k : ℕ) (x : ℝ) :
    (heatLegendreEndpointKernelInternal a b k).eval (a+(b-a)*x) =
      (1/(b-a))*(heatLegendreUnitEndpointKernelInternal k).eval x := by
  simp only [heatLegendreEndpointKernelInternal,eval_mul,eval_add,eval_comp,eval_C,eval_X]
  congr 2
  field_simp [(sub_pos.mpr hab).ne']
  ring

theorem heatLegendreEndpointKernelInternal_degree (a b : ℝ) (hab : a<b) (k : ℕ) :
    (heatLegendreEndpointKernelInternal a b k).natDegree ≤ k := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp,natDegree_linear (by positivity : 1/(b-a) ≠ 0),mul_one]
  exact heatLegendreUnitEndpointKernelInternal_degree k

theorem heatLegendreEndpointKernelInternal_eval_right (a b : ℝ) (hab : a<b) (k : ℕ) :
    (heatLegendreEndpointKernelInternal a b k).eval b = ((k:ℝ)+1)^2/(b-a) := by
  have h := pullback a b hab k 1
  rw [mul_one,add_sub_cancel,heatLegendreUnitEndpointKernelInternal_eval_one] at h
  rw [h]
  ring

theorem heatLegendreEndpointKernelInternal_reproduces (a b : ℝ) (hab : a<b) (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (∫ t in a..b, (heatLegendreEndpointKernelInternal a b k).eval t*q.eval t) = q.eval b := by
  let A : ℝ[X] := C (b-a)*X+C a
  have hd : (q.comp A).natDegree ≤ k := by
    rw [natDegree_comp,show A.natDegree=1 from natDegree_linear (sub_pos.mpr hab).ne',mul_one]
    exact hq
  have he (x : ℝ) : (q.comp A).eval x=q.eval (a+(b-a)*x) := by simp [A,mul_comm,add_comm]
  have h := intervalIntegral.smul_integral_comp_add_mul (f := fun t => (heatLegendreEndpointKernelInternal a b k).eval t*q.eval t)
    (a := (0:ℝ)) (b := 1) (b-a) a
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one,add_sub_cancel] at h
  rw [← h]
  simp_rw [pullback a b hab,← he,mul_assoc]
  rw [intervalIntegral.integral_const_mul,heatLegendreUnitEndpointKernelInternal_reproduces k _ hd,he,mul_one,add_sub_cancel]
  field_simp [(sub_pos.mpr hab).ne']

theorem heatLegendreEndpointKernelInternal_norm_sq (a b : ℝ) (hab : a<b) (k : ℕ) :
    (∫ t in a..b, ((heatLegendreEndpointKernelInternal a b k).eval t)^2) = ((k:ℝ)+1)^2/(b-a) := by
  simpa only [sq,heatLegendreEndpointKernelInternal_eval_right a b hab k] using
    heatLegendreEndpointKernelInternal_reproduces a b hab k _ (heatLegendreEndpointKernelInternal_degree a b hab k)

end SpaceTimeOptimality.Optimality
