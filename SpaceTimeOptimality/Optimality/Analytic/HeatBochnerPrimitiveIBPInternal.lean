module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration by parts for a Bochner primitive

The time derivative is only an `L²` class. The proof uses Fubini on the
time-order triangle, so it asks for no pointwise derivative of the primitive.
-/

public section

open TopologicalSpace MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

private theorem heatBochnerPrimitive_left_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b t : ℝ) (ht : t ∈ Ioo a b) (g : ℝ → E) :
    (∫ s : ℝ, (if s ≤ t then g s else 0) ∂(volume.restrict (Ioo a b))) =
      ∫ s in a..t, g s := by
  have hfun : (fun s : ℝ => if s ≤ t then g s else 0) = (Iic t).indicator g := by
    funext s
    simp [Set.indicator, Set.mem_Iic]
  rw [hfun, integral_indicator measurableSet_Iic]
  rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
  have hset : Ioo a b ∩ Iic t = Ioc a t := by
    ext s
    simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc]
    constructor
    · rintro ⟨⟨has, _⟩, hst⟩
      exact ⟨has, hst⟩
    · rintro ⟨has, hst⟩
      exact ⟨⟨has, lt_of_le_of_lt hst ht.2⟩, hst⟩
  rw [hset]
  exact (intervalIntegral.integral_of_le ht.1.le).symm

private theorem heatBochnerPrimitive_right_integral
    (a b s : ℝ) (hs : s ∈ Ioo a b)
    (φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ, (if s ≤ t then deriv φ t else 0) ∂(volume.restrict (Ioo a b))) =
      -φ s := by
  have hfun : (fun t : ℝ => if s ≤ t then deriv φ t else 0) =
      (Ici s).indicator (deriv φ) := by
    funext t
    simp [Set.indicator, Set.mem_Ici]
  rw [hfun, integral_indicator measurableSet_Ici]
  rw [Measure.restrict_restrict measurableSet_Ici, Set.inter_comm]
  have hset : Ioo a b ∩ Ici s = Ico s b := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
    constructor
    · rintro ⟨⟨_, htb⟩, hst⟩
      exact ⟨hst, htb⟩
    · rintro ⟨hst, htb⟩
      exact ⟨⟨lt_of_lt_of_le hs.1 hst, htb⟩, hst⟩
  rw [hset, integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hs.2.le]
  have hcont : Continuous (deriv φ) := φ.contDiff.continuous_deriv (by simp)
  have hderiv : (∫ t in s..b, deriv φ t) = φ b - φ s :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (φ.contDiff.differentiable (by simp)) t)
      (hcont.intervalIntegrable s b)
  rw [hderiv]
  have hb : φ b = 0 := φ.zero_on_compl (by simp)
  simp [hb]

/-- The Bochner primitive of an actual restricted `L²` class has the exact
compact-test integration-by-parts identity on the open time interval. -/
theorem heatBochnerPrimitiveIBPInternal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (_hab : a < b)
    (g : Lp E 2 (volume.restrict (Ioo a b)))
    (φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤) :
    (∫ t : ℝ, (deriv φ t) •
      (∫ s in a..t, (g s : E)) ∂(volume.restrict (Ioo a b))) =
    -(∫ t : ℝ, φ t • (g t : E) ∂(volume.restrict (Ioo a b))) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let K : ℝ → ℝ → E := fun t s =>
    if s ≤ t then (deriv φ t) • (g s : E) else 0
  have hg : Integrable (g : ℝ → E) μ :=
    (Lp.memLp g).integrable (by norm_num)
  have hφ : Integrable (deriv φ) μ := by
    have hc : Continuous (deriv φ) := φ.contDiff.continuous_deriv (by simp)
    have hs : HasCompactSupport (deriv φ) := φ.hasCompactSupport.deriv
    exact (hc.integrable_of_hasCompactSupport hs).mono_measure Measure.restrict_le_self
  have hK : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hbase : Integrable
        (fun p : ℝ × ℝ => (deriv φ p.1) • (g p.2 : E)) (μ.prod μ) :=
      hφ.smul_prod hg
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact hbase.indicator hset
  have hleft (t : ℝ) :
      (∫ s : ℝ, K t s ∂μ) =
        (deriv φ t) • (∫ s : ℝ, (if s ≤ t then (g s : E) else 0) ∂μ) := by
    calc
      (∫ s : ℝ, K t s ∂μ) =
          ∫ s : ℝ, (deriv φ t) • (if s ≤ t then (g s : E) else 0) ∂μ := by
            congr 1
            funext s
            by_cases hs : s ≤ t <;> simp [K, hs]
      _ = _ := integral_smul _ _
  have hright (s : ℝ) :
      (∫ t : ℝ, K t s ∂μ) =
        (∫ t : ℝ, (if s ≤ t then deriv φ t else 0) ∂μ) • (g s : E) := by
    calc
      (∫ t : ℝ, K t s ∂μ) =
          ∫ t : ℝ, (if s ≤ t then deriv φ t else 0) • (g s : E) ∂μ := by
            congr 1
            funext t
            by_cases ht : s ≤ t <;> simp [K, ht]
      _ = _ := integral_smul_const _ _
  have hswap :
      (∫ t : ℝ, ∫ s : ℝ, K t s ∂μ ∂μ) =
        ∫ s : ℝ, ∫ t : ℝ, K t s ∂μ ∂μ :=
    integral_integral_swap hK
  change (∫ t : ℝ, (deriv φ t) •
      (∫ s in a..t, (g s : E)) ∂μ) =
    -(∫ t : ℝ, φ t • (g t : E) ∂μ)
  calc
    (∫ t : ℝ, (deriv φ t) •
        (∫ s in a..t, (g s : E)) ∂μ) =
        ∫ t : ℝ, ∫ s : ℝ, K t s ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      rw [hleft, heatBochnerPrimitive_left_integral a b t ht (g : ℝ → E)]
    _ = ∫ s : ℝ, ∫ t : ℝ, K t s ∂μ ∂μ := hswap
    _ = ∫ s : ℝ, (-φ s) • (g s : E) ∂μ := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
      rw [hright, heatBochnerPrimitive_right_integral a b s hs φ]
    _ = -(∫ s : ℝ, φ s • (g s : E) ∂μ) := by
      simp_rw [neg_smul]
      exact integral_neg _

end SpaceTimeOptimality.Optimality
