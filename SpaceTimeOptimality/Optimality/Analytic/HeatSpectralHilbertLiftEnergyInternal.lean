module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Exact finite coordinate integration for the vector temporal lift. -/
public section
open MeasureTheory Set
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- A continuous vector function on a closed physical slab has an actual L²
restriction to its interior. -/
theorem heatSpectral_continuousOn_memLp_Ioo_internal
    {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  exact ((memLp_two_iff_integrable_sq_norm
    (hf.aestronglyMeasurable measurableSet_Icc)).mpr
      (hf.norm.pow 2).integrableOn_Icc).mono_measure
        (Measure.restrict_mono_set volume Ioo_subset_Icc_self)

/-- Finite pointwise coordinate identities integrate exactly, without a
cardinality factor or additional integrability premise on the quadratic form. -/
theorem heatSpectral_integralCoordinates_internal
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (c : ι → E →L[ℝ] ℝ) (e : ι → ℝ) (Q : E → ℝ)
    (hQ : ∀ x, Q x = ∑ m, e m * (c m x)^2)
    {μ : Measure ℝ} (f : ℝ → E) (hf : MemLp f 2 μ) :
    (∫ t, Q (f t) ∂μ) = ∑ m, e m * (∫ t, (c m (f t))^2 ∂μ) := by
  have hi (m : ι) : Integrable (fun t => (c m (f t))^2) μ := by
    have hm := (c m).comp_memLp' hf
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  simp_rw [hQ]
  rw [integral_finsetSum Finset.univ (fun m _ => (hi m).const_mul (e m))]
  simp only [integral_const_mul]

end SpaceTimeOptimality.Optimality
