module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeReflectedIncrementInternal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The derivative of a Bochner H¹ load on an initial interval restricts to
the unique derivative on each refined interval in the data oscillation. -/

public section

open MeasureTheory Set TopologicalSpace
open scoped Interval

namespace SpaceTimeOptimality.Optimality

/-- Equality almost everywhere of two primitives on an arbitrary physical
slab determines their L² derivatives. -/
theorem heatSlab_derivative_eq_of_ae_eq_primitives
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a < b) (f g : Lp E 2 (volume.restrict (Ioo a b)))
    (F G : ℝ → E) (heq : F =ᵐ[volume.restrict (Ioo a b)] G)
    (hf : ∀ t ∈ Icc a b, F t - F a = ∫ s in a..t, (f s : E))
    (hg : ∀ t ∈ Icc a b, G t - G a = ∫ s in a..t, (g s : E)) : f = g := by
  let μ := volume.restrict (Ioo a b)
  have hfl := (Lp.memLp f).locallyIntegrable (by norm_num : 1 ≤ (2 : ENNReal))
  have hgl := (Lp.memLp g).locallyIntegrable (by norm_num : 1 ≤ (2 : ENNReal))
  have hz : ∀ᵐ t ∂μ, t ∈ Ioo a b → f t - g t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hfl.sub hgl).locallyIntegrableOn _)
    intro q hqd hqc hqs
    let φ : TestFunction (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤ := ⟨q,hqd,hqc,hqs⟩
    have H : (∫ t, φ t • f t ∂μ) = ∫ t, φ t • g t ∂μ := by
      rw [heatReflectedPrimitive_compactTestIBP_internal a b hab f F hf φ,
        heatReflectedPrimitive_compactTestIBP_internal a b hab g G hg φ]
      congr 1
      apply integral_congr_ae
      filter_upwards [heq] with t ht
      rw [ht]
    change (∫ t, φ t • (f t - g t) ∂μ) = 0
    simp_rw [smul_sub]
    rw [integral_sub (hfl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)
      (hgl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport), H, sub_self]
  apply Lp.ext
  filter_upwards [hz, self_mem_ae_restrict (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with t ht hmem
  exact sub_eq_zero.mp (ht hmem)

/-- Restriction of an actual L² derivative gives a primitive on every
positive-length subinterval, with its own incoming trace. -/
theorem heatSlab_existsUnique_derivative_on_subinterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b c d : ℝ} (hleft : a ≤ c) (hcd : c < d) (hright : d ≤ b)
    (f : Lp E 2 (volume.restrict (Ioo a b))) (F : ℝ → E)
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ x in s..t, (f x : E)) :
    ∃! g : Lp E 2 (volume.restrict (Ioo c d)),
      ∀ s ∈ Icc c d, ∀ t ∈ Icc c d, F t - F s = ∫ x in s..t, (g x : E) := by
  have hsub : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hleft hright
  have hmem := (Lp.memLp f).mono_measure (Measure.restrict_mono_set volume hsub)
  let g := hmem.toLp f
  have hfg : (g : ℝ → E) =ᵐ[volume.restrict (Ioo c d)] f := hmem.coeFn_toLp
  have hprop (s : ℝ) (hs : s ∈ Icc c d) (t : ℝ) (ht : t ∈ Icc c d) :
      F t - F s = ∫ x in s..t, (g x : E) := by
    rw [hinc s (Icc_subset_Icc hleft hright hs) t (Icc_subset_Icc hleft hright ht)]
    apply intervalIntegral.integral_congr_ae_restrict
    have hsI : Ι s t ⊆ Icc c d := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)
    have hm : volume.restrict (Icc c d) = volume.restrict (Ioo c d) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    exact hfg.symm.filter_mono (ae_mono (hm ▸ Measure.restrict_mono_set volume hsI))
  refine ⟨g,hprop,?_⟩
  intro u hu
  exact heatSlab_derivative_eq_of_ae_eq_primitives hcd u g F F Filter.EventuallyEq.rfl
    (hu c ⟨le_rfl,hcd.le⟩) (hprop c ⟨le_rfl,hcd.le⟩)

end SpaceTimeOptimality.Optimality
