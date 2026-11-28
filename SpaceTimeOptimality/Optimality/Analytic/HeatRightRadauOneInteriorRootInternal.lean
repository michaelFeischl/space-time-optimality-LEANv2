module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauZeroMomentSignInternal
public import Mathlib.Topology.Order.IntermediateValue

/-!
# One interior root of the right-Radau orthogonal polynomial

The full `j+1` distinct simple-root theorem is a separate obligation.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Every constructed monic `(1-t)`-orthogonal polynomial of positive degree
has at least one root in the open unit interval. -/
theorem heatRightRadauOrthogonalPolynomial_exists_interior_root_internal (j : ℕ) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      (heatRightRadauOrthogonalPolynomial_internal j).eval t = 0 := by
  let p := heatRightRadauOrthogonalPolynomial_internal j
  have hcont : Continuous (fun t : ℝ => p.eval t) := p.continuous
  have hint : Integrable (fun t : ℝ => (1 - t) * p.eval t)
      (volume.restrict (Ioo 0 1)) := by
    have hcont' : Continuous (fun t : ℝ => (1 - t) * p.eval t) := by fun_prop
    exact (hcont'.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hzero : (∫ t : ℝ, (1 - t) * p.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0 := by
    have h := heatRightRadauOrthogonalPolynomial_test_internal j 1 (by simp)
    simpa only [eval_one, mul_one, p] using h
  obtain ⟨x, hx, hxle⟩ :=
    heatRightRadauZeroMoment_exists_nonpos_internal (fun t => p.eval t) hint hzero
  obtain ⟨y, hy, hyle⟩ :=
    heatRightRadauZeroMoment_exists_nonneg_internal (fun t => p.eval t) hint hzero
  have hzeroMem : (0 : ℝ) ∈ Icc (p.eval x) (p.eval y) := ⟨hxle, hyle⟩
  obtain ⟨t, ht, hteq⟩ :=
    isPreconnected_Ioo.intermediate_value hx hy hcont.continuousOn hzeroMem
  exact ⟨t, ht, hteq⟩

end SpaceTimeOptimality.Optimality
