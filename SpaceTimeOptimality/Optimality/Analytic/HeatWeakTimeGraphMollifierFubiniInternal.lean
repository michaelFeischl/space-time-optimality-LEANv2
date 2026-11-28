module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphConcreteMollifierInternal
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Fubini integrability for the exact whole-line mollifier
-/

public section

open MeasureTheory TopologicalSpace Function
open scoped ENNReal Convolution

namespace SpaceTimeOptimality.Optimality

/-- Compactly supported whole-line Bochner `L²` fields are `L¹`; this
supplies the product-integrability input to the convolution Fubini theorem. -/
theorem heatBochnerL2_compact_integrable_internal
    {E : Type*} [NormedAddCommGroup E]
    (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) : Integrable u volume := by
  have hzero : ∀ t : ℝ, t ∉ tsupport u → u t = 0 := by
    intro t ht
    have hs : t ∉ support u := fun h => ht (subset_tsupport u h)
    simpa only [mem_support, not_not] using hs
  exact memLp_one_iff_integrable.mp
    (hu.mono_exponent_of_measure_support_ne_top hzero
      hcompact.isCompact.measure_lt_top.ne (by norm_num : (1 : ℝ≥0∞) ≤ 2))

/-- The exact scalar-kernel/vector-field integrand for a concrete
mollification is Bochner integrable on the time-product measure. -/
theorem heatTimeUnitMollifier_convolution_product_integrable_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) (m : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      ContinuousLinearMap.lsmul ℝ ℝ
        ((heatTimeUnitMollifierInternal m).normed volume p.2)
        (u (p.1 - p.2))) (volume.prod volume) := by
  have hρ : Integrable ((heatTimeUnitMollifierInternal m).normed volume) volume :=
    ((heatTimeUnitMollifierInternal m).contDiff_normed
      (n := (⊤ : ℕ∞))).continuous.integrable_of_hasCompactSupport
      (heatTimeUnitMollifierInternal m).hasCompactSupport_normed
  exact hρ.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
    (heatBochnerL2_compact_integrable_internal u hu hcompact)

/-- Fubini may be applied on any physical time set to the same concrete
kernel/field integrand. This is the set-integral identity needed to
identify the concrete convolution with the orbit-average `Lp` class. -/
theorem heatTimeUnitMollifier_convolution_setIntegral_swap_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (hu : MemLp u 2 volume)
    (hcompact : HasCompactSupport u) (m : ℕ) (s : Set ℝ) :
    (∫ t in s, ∫ h : ℝ,
      ContinuousLinearMap.lsmul ℝ ℝ
        ((heatTimeUnitMollifierInternal m).normed volume h)
        (u (t - h)) ∂volume) =
    ∫ h : ℝ, ∫ t in s,
      ContinuousLinearMap.lsmul ℝ ℝ
        ((heatTimeUnitMollifierInternal m).normed volume h)
        (u (t - h)) ∂volume := by
  have hprod := heatTimeUnitMollifier_convolution_product_integrable_internal
    u hu hcompact m
  have hprod' : Integrable (fun p : ℝ × ℝ =>
      ContinuousLinearMap.lsmul ℝ ℝ
        ((heatTimeUnitMollifierInternal m).normed volume p.2)
        (u (p.1 - p.2)))
      ((volume.restrict s).prod volume) :=
    hprod.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact integral_integral_swap hprod'

end SpaceTimeOptimality.Optimality
