module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauLegendreNodalEnergyInternal
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Sharp right-Radau defect stability for degree-bounded real Hilbert-valued
polynomials on the physical time slab. -/

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The upper Legendre mode is orthogonal to the scalar lower polynomial.
This gives a lower bound on the full energy in terms of the top monomial coefficient. -/
theorem heatShiftedLegendreInternal_coefficient_le_energy (k : ℕ) (hk : 0<k) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (q.coeff k / ((k+k).choose k : ℝ))^2 / (2*(k:ℝ)+1) ≤ ∫ t in (0:ℝ)..1, (q.eval t)^2 := by
  let L := heatShiftedLegendreInternal k
  let c : ℝ := (k+k).choose k
  have hc : c ≠ 0 := by dsimp only [c]; exact_mod_cast (Nat.choose_pos (Nat.le_add_right k k)).ne'
  let a := q.coeff k / c
  let r := q - C a * L
  have hr : r.natDegree < k := by
    have hle : r.natDegree ≤ k := (natDegree_sub_le _ _).trans
      (max_le hq ((natDegree_C_mul_le a L).trans_eq (heatShiftedLegendreInternal_natDegree k)))
    apply lt_of_le_of_ne hle
    intro he
    have hzero : r.coeff k = 0 := by
      rw [show r.coeff k = q.coeff k - a*L.coeff k by simp [r],show L.coeff k = c from heatShiftedLegendreInternal_top k]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hc).symm
    by_cases hz : r=0
    · simpa [hz] using (he ▸ hk : 0 < r.natDegree)
    · have hcoeff : r.coeff k ≠ 0 := by rw [← he,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hz
      exact hcoeff hzero
  have orth := heatShiftedLegendreInternal_orthogonal k r hr
  have hfun (t : ℝ) : (q.eval t)^2 = (r.eval t)^2 + a^2*(L.eval t)^2 + (2*a)*(r.eval t*L.eval t) := by
    simp only [r,eval_sub,eval_mul,eval_C]
    ring
  have hrI : IntervalIntegrable (fun t : ℝ => (r.eval t)^2) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) ..
  have hLI : IntervalIntegrable (fun t : ℝ => a^2*(L.eval t)^2) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) ..
  have hcI : IntervalIntegrable (fun t : ℝ => (2*a)*(r.eval t*L.eval t)) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) ..
  simp_rw [hfun]
  rw [intervalIntegral.integral_add (hrI.add hLI) hcI,intervalIntegral.integral_add hrI hLI,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,orth,mul_zero,add_zero,heatShiftedLegendreInternal_norm_sq]
  change a^2/(2*(k:ℝ)+1) ≤ _
  rw [mul_one_div]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _))

private theorem scalar_eval (p : PolynomialModule ℝ ℝ) (t : ℝ) :
    (PolynomialModule.equivPolynomial p).eval t = PolynomialModule.eval t p := by
  simp only [Polynomial.eval_eq_sum,PolynomialModule.eval]
  change p.coeff.sum (fun e a => a*t^e) = p.coeff.sum (fun e a => t^e • a)
  simp [smul_eq_mul,mul_comm]

private theorem norm_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (hab : a < b) (p : PolynomialModule ℝ E) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab p‖^2 = ∫ t in a..b, ‖PolynomialModule.eval t p‖^2 := by
  let z := heatPolynomialModule_evalLp_Ioc_internal a b hab p
  rw [← real_inner_self_eq_norm_sq z,L2.inner_def,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal p a b hab).coeFn_toLp] with t ht
  change inner ℝ (z t) (z t) = _
  exact (real_inner_self_eq_norm_sq _).trans (congrArg (fun x : E => ‖x‖^2) ht)

/-- On a physical interval of length h, the leading coefficient measured in
a real Hilbert fiber obeys the sharp scalar leading-Legendre-mode bound. -/
theorem heatRadauHilbertLeadingCoefficient_physical_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (hab : a < b) (k : ℕ) (hk : 0 < k) (p : PolynomialModule ℝ E)
    (hp : ∀ n, k<n → p.coeff n=0) :
    (b-a) * (((‖p.coeff k‖*(b-a)^k)/((k+k).choose k : ℝ))^2/(2*(k:ℝ)+1)) ≤
      ‖heatPolynomialModule_evalLp_Ioc_internal a b hab p‖^2 := by
  let h := b-a
  have hh : 0<h := sub_pos.mpr hab
  by_cases hzero : p.coeff k = 0
  · simp [hzero]
  let v := (‖p.coeff k‖⁻¹ : ℝ) • p.coeff k
  have hn := norm_ne_zero_iff.mpr hzero
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,hn]
  let G := (innerSL ℝ v).toLinearMap
  let q := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ G p)
  have hcoef (n : ℕ) : q.coeff n = inner ℝ v (p.coeff n) := rfl
  have htop : q.coeff k = ‖p.coeff k‖ := by
    rw [hcoef,show inner ℝ v (p.coeff k) = ‖p.coeff k‖⁻¹ * ‖p.coeff k‖^2 by
      simp [v,real_inner_smul_left]]
    field_simp
  have hdegree : q.natDegree = k := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hg
      rw [hcoef,hp n hg,inner_zero_right]
    · rwa [htop]
  have heval (t : ℝ) : q.eval t = inner ℝ v (PolynomialModule.eval t p) :=
    (scalar_eval _ t).trans (PolynomialModule.eval_map ℝ G p t)
  let A : ℝ[X] := C h * X + C a
  have hA : A.natDegree = 1 := by simp [A,natDegree_C_mul_X _ hh.ne']
  have hAtop : A.leadingCoeff = h := by rw [← coeff_natDegree,hA]; simp [A]
  have hqA : (q.comp A).natDegree = k := by rw [natDegree_comp,hdegree,hA,mul_one]
  have ht : (q.comp A).coeff k = ‖p.coeff k‖*h^k := by
    have he := coeff_comp_degree_mul_degree (p := q) (q := A) (hA ▸ one_ne_zero)
    rw [hA,mul_one,← coeff_natDegree (p := q),hdegree,htop,hAtop] at he
    exact he
  have hscalar := heatShiftedLegendreInternal_coefficient_le_energy k hk (q.comp A) hqA.le
  rw [ht] at hscalar
  have hsub : (∫ t in (0:ℝ)..1, ((q.comp A).eval t)^2) ≤ (∫ t in (0:ℝ)..1, ‖PolynomialModule.eval (a+h*t) p‖^2) := by
    have hc : Continuous (fun t : ℝ => PolynomialModule.eval (a+h*t) p) :=
      (heatTemporalPolynomial_eval_continuous_internal p).comp (by fun_prop)
    apply intervalIntegral.integral_mono_on zero_le_one (((q.comp A).continuous.pow 2).intervalIntegrable ..)
      ((hc.norm.pow 2).intervalIntegrable ..)
    intro t _
    have hinner := abs_real_inner_le_norm v (PolynomialModule.eval (a+h*t) p)
    rw [hv,one_mul] at hinner
    change ((q.comp A).eval t)^2 ≤ ‖PolynomialModule.eval (a+h*t) p‖^2
    simp only [eval_comp,A,eval_add,eval_mul,eval_C,eval_X]
    rw [add_comm,heval,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
  have hscaled := mul_le_mul_of_nonneg_left (hscalar.trans hsub) hh.le
  rw [norm_eq_integral]
  apply hscaled.trans_eq
  have he := intervalIntegral.smul_integral_comp_add_mul (f := fun t => ‖PolynomialModule.eval t p‖^2) (a := (0:ℝ)) (b := 1) h a
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one] at he
  rwa [show a+h=b by dsimp [h]; ring] at he

/-- The physical defect obeys the manuscript's specified numerical factor
sqrt(4k/(2k−1)) in every real Hilbert fiber and on every time slab. -/
theorem TimePartition.radauPolynomialDefectLpInternal_norm_le_sharp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : {t : ℝ // 0<t}} (P : TimePartition T) (s : Fin P.slabCount) (j : ℕ)
    (p : PolynomialModule ℝ E) (hp : ∀ n, j+2<n → p.coeff n=0) :
    let k : ℝ := j+2
    ‖P.radauPolynomialDefectLpInternal s j p‖ ≤ Real.sqrt (4*k/(2*k-1)) *
      ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (P.cut_strictMono s.castSucc_lt_succ) p‖ := by
  intro K
  let k := j+2
  let h := P.slabLength s
  let c : ℝ := (k+k).choose k
  have hc : c ≠ 0 := by dsimp only [c]; exact_mod_cast (Nat.choose_pos (Nat.le_add_right k k)).ne'
  have hplus : 0<2*K+1 := by dsimp [K]; positivity
  have hminus : 0<2*K-1 := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hK : (k:ℝ) = K := by simp [k,K]
  have he := heatRadauDefectUnitEnergy_legendre_internal j
  change c^2*heatRadauDefectUnitEnergyInternal j = 1/(2*(k:ℝ)+1)+1/(2*((j+1:ℕ):ℝ)+1) at he
  rw [hK,show 2*((j+1:ℕ):ℝ)+1 = 2*K-1 by dsimp [K]; push_cast; ring] at he
  have he' : (2*K+1)*(c^2*heatRadauDefectUnitEnergyInternal j) = 4*K/(2*K-1) := by rw [he]; field_simp; ring
  have hcoef := heatRadauHilbertLeadingCoefficient_physical_internal _ _ (P.cut_strictMono s.castSucc_lt_succ) k (by dsimp [k]; omega) p hp
  rw [hK] at hcoef
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [P.radauPolynomialDefectLpInternal_norm_sq,mul_pow,Real.sq_sqrt (div_nonneg (by dsimp [K]; positivity) hminus.le)]
  calc
    _ = ((2*K+1)*(c^2*heatRadauDefectUnitEnergyInternal j)) * (h*((‖p.coeff k‖*h^k/c)^2/(2*K+1))) := by
      change heatRadauDefectUnitEnergyInternal j * h^(2*k+1)*‖p.coeff k‖^2 = _
      rw [show 2*k+1=k*2+1 by omega,pow_succ,pow_mul]
      field_simp
    _ ≤ _ := by rw [he']; exact mul_le_mul_of_nonneg_left hcoef (div_nonneg (by dsimp [K]; positivity) hminus.le)

end SpaceTimeOptimality.Optimality
