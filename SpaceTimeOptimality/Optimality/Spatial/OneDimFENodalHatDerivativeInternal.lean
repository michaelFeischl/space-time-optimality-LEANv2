module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFENodalHatRawInternal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The exact zero-mean, piecewise-constant derivative of a scalar nodal tent. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def oneDimFENodalHatDerivativeInternal (a b c x : ℝ) : ℝ :=
  (Ioo a b).indicator (fun _ => 1 / (b-a)) x -
    (Ioo b c).indicator (fun _ => 1 / (c-b)) x

theorem oneDimFENodalHatDerivativeInternal_memLp
    (a b c : ℝ) :
    MemLp (oneDimFENodalHatDerivativeInternal a b c) 2 volume := by
  unfold oneDimFENodalHatDerivativeInternal
  apply MemLp.sub
  · exact memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet _
      (Or.inr (by simp [Real.volume_Ioo]))
  · exact memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet _
      (Or.inr (by simp [Real.volume_Ioo]))

theorem oneDimFENodalHatDerivativeInternal_integral_zero
    {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (∫ x : ℝ, oneDimFENodalHatDerivativeInternal a b c x) = 0 := by
  have hleft : Integrable ((Ioo a b).indicator (fun _ : ℝ => 1 / (b-a))) volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_Ioo.nullMeasurableSet _
        (Or.inr (by simp [Real.volume_Ioo])))
  have hright : Integrable ((Ioo b c).indicator (fun _ : ℝ => 1 / (c-b))) volume :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_Ioo.nullMeasurableSet _
        (Or.inr (by simp [Real.volume_Ioo])))
  simp only [oneDimFENodalHatDerivativeInternal, integral_sub hleft hright,
    integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le hab.le,
    Real.volume_real_Ioo_of_le hbc.le, smul_eq_mul]
  have hba : b-a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hcb : c-b ≠ 0 := ne_of_gt (sub_pos.mpr hbc)
  field_simp
  ring

end SpaceTimeOptimality.Optimality
