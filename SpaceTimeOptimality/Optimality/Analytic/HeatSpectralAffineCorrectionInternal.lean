module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic

/-! Scalar endpoint corrections in one stiffness eigenmode, for the
continuous polynomial construction in the spectral time comparison. -/

public section

open MeasureTheory Polynomial Set

namespace SpaceTimeOptimality.Optimality

/-- The affine polynomial with increments prescribed at the two physical
endpoints. The coordinate is physical time, including the time origin. -/
@[expose] noncomputable def heatSpectralAffineCorrectionInternal (t₀ s a b : ℝ) : ℝ[X] :=
  C a + C ((b-a)/s) * (X-C t₀)

theorem heatSpectralAffineCorrection_endpoints_internal {s : ℝ} (hs : 0<s) (t₀ a b : ℝ) :
    (heatSpectralAffineCorrectionInternal t₀ s a b).eval t₀=a ∧
    (heatSpectralAffineCorrectionInternal t₀ s a b).eval (t₀+s)=b := by
  simp [heatSpectralAffineCorrectionInternal,hs.ne']

/-- Uniform physical graph energy of the actual scalar affine polynomial
and its derivative. The estimate also applies on short intervals. -/
theorem heatSpectralAffineCorrection_energy_internal {eig s : ℝ} (heig : 0<eig) (hs : 0<s) (t₀ a b : ℝ) :
    let P := heatSpectralAffineCorrectionInternal t₀ s a b
    eig*(∫ t in t₀..t₀+s, (P.eval t)^2) + eig⁻¹*(∫ t in t₀..t₀+s, (P.derivative.eval t)^2)
      ≤ (eig*s+2/(eig*s))*(a^2+b^2) := by
  intro P
  have ht : t₀≤t₀+s := by linarith
  have hval (t : ℝ) (h : t∈Icc t₀ (t₀+s)) : (P.eval t)^2≤a^2+b^2 := by
    let w := (t-t₀)/s
    have hw : 0≤w := div_nonneg (sub_nonneg.mpr h.1) hs.le
    have hw1 : w≤1 := (div_le_one₀ hs).mpr (by linarith [h.2])
    have he : P.eval t=(1-w)*a+w*b := by
      simp only [P,heatSpectralAffineCorrectionInternal,eval_add,eval_C,eval_mul,eval_sub,eval_X,w]
      ring
    rw [he]
    nlinarith only [mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw1)) (sq_nonneg (a-b)),
      mul_nonneg hw (sq_nonneg a),mul_nonneg (sub_nonneg.mpr hw1) (sq_nonneg b)]
  have hmass := intervalIntegral.integral_mono_on (μ:=volume) ht ((P.continuous.pow 2).intervalIntegrable ..)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => a^2+b^2) volume t₀ (t₀+s)) hval
  rw [intervalIntegral.integral_const,smul_eq_mul] at hmass
  have hd (t : ℝ) : P.derivative.eval t=(b-a)/s := by simp [P,heatSpectralAffineCorrectionInternal]
  simp_rw [hd]
  rw [intervalIntegral.integral_const,smul_eq_mul]
  have hstiff : eig⁻¹*((t₀+s-t₀)*((b-a)/s)^2)≤(2/(eig*s))*(a^2+b^2) := by
    field_simp [heig.ne',hs.ne']
    nlinarith [sq_nonneg (a+b)]
  change (∫ t in t₀..t₀+s, (P.eval t)^2)≤(t₀+s-t₀)*(a^2+b^2) at hmass
  exact (add_le_add (mul_le_mul_of_nonneg_left hmass heig.le) hstiff).trans_eq (by ring)

/-- On a long interval λs≥1, the correction consumes at most three
times the mass-weighted endpoint increments, uniformly in the mode. -/
theorem heatSpectralAffineCorrection_long_energy_internal {eig s : ℝ} (heig : 0<eig) (hs : 0<s)
    (hlong : 1≤eig*s) (t₀ a b : ℝ) :
    let P := heatSpectralAffineCorrectionInternal t₀ s a b
    eig*(∫ t in t₀..t₀+s, (P.eval t)^2) + eig⁻¹*(∫ t in t₀..t₀+s, (P.derivative.eval t)^2)
      ≤ 3*eig*s*(a^2+b^2) := by
  intro P
  apply (heatSpectralAffineCorrection_energy_internal heig hs t₀ a b).trans
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrec : 2/(eig*s)≤2 := (div_le_iff₀ (mul_pos heig hs)).mpr (by linarith only [hlong])
  linarith only [hlong,hrec]

/-- Two adjacent long slabs share the length-weighted trace. Their
combined mass cost is exactly the harmonic interface weight and is
bounded by the manuscript's minimum-length jump cost. -/
theorem heatSpectralInterfaceCorrection_internal {eig s r : ℝ} (heig : 0<eig) (hs : 0<s) (hr : 0<r) (a b : ℝ) :
    let z := (s*a+r*b)/(s+r)
    eig*s*(z-a)^2+eig*r*(z-b)^2=eig*(s*r/(s+r))*(a-b)^2 ∧
    eig*(s*r/(s+r))*(a-b)^2≤eig*min s r*(a-b)^2 := by
  intro z
  have hden := add_pos hs hr
  constructor
  · dsimp [z]
    field_simp [hden.ne']
    ring
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ heig.le
    apply le_min
    · exact (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg s])
    · exact (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg r])

end SpaceTimeOptimality.Optimality
