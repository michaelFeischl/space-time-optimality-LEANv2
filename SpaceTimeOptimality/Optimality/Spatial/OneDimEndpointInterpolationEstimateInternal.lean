module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! A cellwise endpoint interpolation estimate using the actual interval integral. -/

@[expose] public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem integral_sq_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ) (hg : MemLp g 2 μ) :
    (∫ x, g x ∂μ)^2 ≤ μ.real Set.univ * ∫ x, (g x)^2 ∂μ := by
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have hone : MemLp (fun _ : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using (memLp_const (1 : ℝ) (μ := μ) (p := 2))
  have h := integral_mul_norm_le_Lp_mul_Lq
    Real.HolderConjugate.two_two hg' hone
  simp only [norm_one, mul_one, integral_const, smul_eq_mul] at h
  norm_num at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hsq := (sq_le_sq₀ (integral_nonneg (fun x => abs_nonneg (g x)))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 h
  have hnonneg : 0 ≤ ∫ x, g x ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (g x))
  rw [mul_pow, Real.sq_sqrt hnonneg, Real.sq_sqrt measureReal_nonneg] at hsq
  have habs := norm_integral_le_integral_norm (f := g) (μ := μ)
  simp only [Real.norm_eq_abs] at habs
  have hs := (sq_le_sq₀ (abs_nonneg _) (integral_nonneg (fun x => abs_nonneg (g x)))).2 habs
  rw [sq_abs] at hs
  nlinarith [hsq, hs]

private theorem interval_integral_sq_bound (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    (∫ x in a..b, g x)^2 ≤ (b - a) * ∫ x in a..b, (g x)^2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have h := integral_sq_bound μ g hg
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  simpa [μ, Real.volume_Ioc, max_eq_left (sub_nonneg.mpr hab)] using h

/-- The affine function agreeing with `u` at the endpoints of the cell. -/
noncomputable def oneDimEndpointInterpolant (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  u a + (t - a) / (b - a) * (u b - u a)

@[simp] theorem oneDimEndpointInterpolant_left (a b : ℝ) (u : ℝ → ℝ) :
    oneDimEndpointInterpolant a b u a = u a := by
  simp [oneDimEndpointInterpolant]

@[simp] theorem oneDimEndpointInterpolant_right (a b : ℝ) (hab : a < b)
    (u : ℝ → ℝ) : oneDimEndpointInterpolant a b u b = u b := by
  simp [oneDimEndpointInterpolant, ne_of_gt (sub_pos.mpr hab)]

/-- Cellwise Cauchy–Schwarz for the endpoint secant of a function satisfying FTC. -/
theorem oneDimEndpointSecant_sq_le (a b : ℝ) (hab : a < b)
    (u g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Set.Ioc a b)))
    (hftc : u b - u a = ∫ x in a..b, g x) :
    (u b - u a)^2 ≤ (b - a) * ∫ x in a..b, (g x)^2 := by
  rw [hftc]
  exact interval_integral_sq_bound a b hab.le g hg

/-- The derivative of the endpoint interpolant is the constant cell secant. -/
theorem oneDimEndpointInterpolant_deriv (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    deriv (oneDimEndpointInterpolant a b u) t = (u b - u a) / (b-a) := by
  have hd : HasDerivAt (oneDimEndpointInterpolant a b u) ((u b - u a) / (b-a)) t := by
    unfold oneDimEndpointInterpolant
    convert (((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b-a) |>.mul_const (u b-u a)).const_add (u a) using 1
    funext x
    dsimp
    ring
  exact hd.deriv

/-- The interpolant derivative has no larger squared `L²` seminorm on one cell. -/
theorem oneDimEndpointInterpolant_deriv_sq_integral_le (a b : ℝ) (hab : a < b)
    (u g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Set.Ioc a b)))
    (hftc : u b - u a = ∫ x in a..b, g x) :
    (∫ t in a..b, (deriv (oneDimEndpointInterpolant a b u) t)^2) ≤
      ∫ t in a..b, (g t)^2 := by
  have h := oneDimEndpointSecant_sq_le a b hab u g hg hftc
  simp_rw [oneDimEndpointInterpolant_deriv]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  have hh : 0 < b-a := sub_pos.mpr hab
  rw [show (b-a) * ((u b-u a)/(b-a))^2 = (u b-u a)^2/(b-a) by field_simp]
  exact (div_le_iff₀ hh).2 (by simpa only [mul_comm] using h)

/-- A pointwise cell error estimate from the same FTC representation. -/
theorem oneDimEndpointError_abs_le (a b : ℝ) (hab : a < b)
    (u g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Set.Ioc a b)))
    (hftc : ∀ t ∈ Set.Icc a b, u t - u a = ∫ x in a..t, g x)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    |u t - oneDimEndpointInterpolant a b u t| ≤ 2 * ∫ x in a..b, |g x| := by
  have hgi : IntervalIntegrable (fun x => |g x|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hg.integrable (by norm_num) |>.norm
  have hpart : |∫ x in a..t, g x| ≤ ∫ x in a..b, |g x| := by
    calc
      _ ≤ ∫ x in a..t, |g x| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ x in a..b, |g x| :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall (fun x => abs_nonneg (g x))) hgi
  have hwhole : |∫ x in a..b, g x| ≤ ∫ x in a..b, |g x| :=
    intervalIntegral.abs_integral_le_integral_abs hab.le
  have hθ0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  have hθ1 : (t - a) / (b - a) ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)
  have hθ : |(t - a) / (b - a) * (∫ x in a..b, g x)| ≤
      ∫ x in a..b, |g x| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    calc
      _ ≤ |∫ x in a..b, g x| := mul_le_of_le_one_left (abs_nonneg _) hθ1
      _ ≤ _ := hwhole
  calc
    |u t - oneDimEndpointInterpolant a b u t| =
        |(∫ x in a..t, g x) - ((t-a)/(b-a)) * (∫ x in a..b, g x)| := by
          rw [← hftc t ht, ← hftc b ⟨hab.le, le_rfl⟩]
          unfold oneDimEndpointInterpolant
          congr 1
          ring
    _ ≤ |∫ x in a..t, g x| + |((t-a)/(b-a)) * (∫ x in a..b, g x)| := abs_sub _ _
    _ ≤ 2 * ∫ x in a..b, |g x| := by linarith

/-- The weighted squared `L²` error bound has universal constant `4` and uses only
the current cell length. Measurability is the representative regularity needed to
integrate the error; the FTC identity supplies the approximation estimate. -/
theorem oneDimEndpointError_sq_integral_le (a b : ℝ) (hab : a < b)
    (u g : ℝ → ℝ) (hu : Measurable u)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b)))
    (hftc : ∀ t ∈ Set.Icc a b, u t - u a = ∫ x in a..t, g x) :
    (∫ t in a..b, (u t - oneDimEndpointInterpolant a b u t)^2) ≤
      4 * (b-a)^2 * ∫ x in a..b, (g x)^2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hμ : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hgabs : MemLp (fun x => |g x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using (hg.norm)
  have hE2 := interval_integral_sq_bound a b hab.le (fun x => |g x|) hgabs
  simp only [sq_abs] at hE2
  let E : ℝ := ∫ x in a..b, |g x|
  let G : ℝ := ∫ x in a..b, (g x)^2
  let h : ℝ := b-a
  have hE0 : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall hab.le (fun x => abs_nonneg (g x))
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
      (u t - oneDimEndpointInterpolant a b u t)^2 ≤ 4 * h * G := by
    have he := oneDimEndpointError_abs_le a b hab u g hg hftc t ht
    have he2 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * E)).2 he
    rw [sq_abs] at he2
    dsimp only [E, G, h] at he2 ⊢
    nlinarith [hE2]
  have hinterp : Measurable (oneDimEndpointInterpolant a b u) := by
    unfold oneDimEndpointInterpolant
    fun_prop
  have herror_meas : AEStronglyMeasurable
      (fun t => (u t - oneDimEndpointInterpolant a b u t)^2) μ :=
    ((hu.sub hinterp).pow_const 2).aestronglyMeasurable
  have hpointae : ∀ᵐ t ∂μ,
      (u t - oneDimEndpointInterpolant a b u t)^2 ≤ 4 * h * G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hpoint t ⟨ht.1.le, ht.2⟩
  have herror_bounded : ∀ᵐ t ∂μ,
      ‖(u t - oneDimEndpointInterpolant a b u t)^2‖ ≤ 4 * h * G := by
    filter_upwards [hpointae] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u t - oneDimEndpointInterpolant a b u t))]
    exact ht
  have herror_int : Integrable (fun t => (u t - oneDimEndpointInterpolant a b u t)^2) μ :=
    Integrable.of_bound herror_meas (4*h*G) herror_bounded
  have hbound := integral_mono_ae herror_int (integrable_const (4*h*G)) hpointae
  rw [integral_const] at hbound
  dsimp only [G] at hbound
  rw [intervalIntegral.integral_of_le hab.le] at hbound
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  simpa [μ, h, G, Real.volume_Ioc, max_eq_left (sub_nonneg.mpr hab.le), pow_two,
    mul_assoc, mul_left_comm, mul_comm] using hbound

end SpaceTimeOptimality.Optimality
