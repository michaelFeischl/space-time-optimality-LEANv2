module

public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! The zero-left Bochner primitive is bounded in the actual physical-slab
L² class by the slab length times its derivative's L² norm. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace SpaceTimeOptimality.Optimality

theorem heatLoadSlab_primitive_norm_le_integral_norm_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b)
    (r : Lp E 2 (volume.restrict (Ioo a b)))
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖∫ s in a..t, (r s : E)‖ ≤
      ∫ s : ℝ, ‖r s‖ ∂(volume.restrict (Ioo a b)) := by
  have hrInt : IntervalIntegrable (r : ℝ → E) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp r).integrable (by norm_num))
  have hrNormInt : IntervalIntegrable (fun s : ℝ => ‖r s‖) volume a b :=
    hrInt.norm
  have hmono := intervalIntegral.integral_mono_interval (f := fun s : ℝ => ‖r s‖)
    (c := a) (d := b) le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hrNormInt
  calc
    ‖∫ s in a..t, (r s : E)‖ ≤ ∫ s in a..t, ‖r s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ ∫ s in a..b, ‖r s‖ := hmono
    _ = ∫ s : ℝ, ‖r s‖ ∂(volume.restrict (Ioo a b)) := by
      rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-- Volterra/Poincaré inequality on the actual open-slab restricted Bochner
L² space. The a.e. identity is a local algebraic input; the inequality itself
uses no regularity hypothesis beyond the two genuine L² classes. -/
theorem heatLoadSlab_primitive_L2_sq_le_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (hab : a < b)
    (u r : Lp E 2 (volume.restrict (Ioo a b)))
    (hu : u =ᵐ[volume.restrict (Ioo a b)]
      fun t => ∫ s in a..t, (r s : E)) :
    ‖u‖ ^ 2 ≤ (b - a) ^ 2 * ‖r‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  haveI : IsFiniteMeasure μ := by infer_instance
  let A : ℝ := ∫ s : ℝ, ‖r s‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hpoint : ∀ᵐ t ∂μ, ‖u t‖ ^ 2 ≤ A ^ 2 := by
    filter_upwards [hu, ae_restrict_mem₀ measurableSet_Ioo.nullMeasurableSet] with t ht hmem
    rw [ht]
    have htcc : t ∈ Icc a b := ⟨hmem.1.le, hmem.2.le⟩
    exact (sq_le_sq₀ (norm_nonneg _) hA).mpr
      (heatLoadSlab_primitive_norm_le_integral_norm_internal a b hab r t htcc)
  have huInt : Integrable (fun t : ℝ => ‖u t‖ ^ 2) μ :=
    (Lp.memLp u).integrable_norm_pow (by decide)
  have hconstInt : Integrable (fun _ : ℝ => A ^ 2) μ := integrable_const _
  have hmono := integral_mono_ae huInt hconstInt hpoint
  have hwidth : (∫ _ : ℝ, A ^ 2 ∂μ) = (b - a) * A ^ 2 := by
    simp [μ, Real.volume_Ioo, hab.le, measureReal_def]
  have hL2 : ‖u‖ ^ 2 ≤ (b - a) * A ^ 2 := by
    calc
      ‖u‖ ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 ∂μ :=
        (heatLoadSlab_norm_sq_integral_internal a b u).symm
      _ ≤ ∫ _ : ℝ, A ^ 2 ∂μ := hmono
      _ = _ := hwidth
  have hCS := heatLoadSlab_integral_norm_sq_le_internal a b hab r
  have hwidth_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hmul := mul_le_mul_of_nonneg_left hCS hwidth_nonneg
  nlinarith [hL2]

end SpaceTimeOptimality.Optimality
