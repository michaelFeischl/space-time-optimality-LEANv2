module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalCoeffsInternal
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality.Provider

private theorem lowDegree_eval_fin (j : ℕ) (q : ℝ[X])
    (hq : q.natDegree ≤ j) (t : ℝ) :
    q.eval t = ∑ i : Fin (j + 1), q.coeff i.val * t ^ i.val := by
  have hlt : q.natDegree < j + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hlt]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem weightedMoment_monomials_to_all
    (j : ℕ) (c : Fin (j + 1) → ℝ)
    (h : ∀ m : Fin (j + 1),
      (∫ t : ℝ, (1 - t) *
        (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val
        ∂(volume.restrict (Ioo 0 1))) = 0)
    (q : ℝ[X]) (hq : q.natDegree ≤ j) :
    (∫ t : ℝ, (1 - t) *
      (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0 := by
  have hint (i : Fin (j + 1)) :
      Integrable (fun t : ℝ => (1 - t) *
        (t ^ (j + 1) - ∑ k : Fin (j + 1), t ^ k.val * c k) * t ^ i.val)
        (volume.restrict (Ioo 0 1)) := by
    have hcont : Continuous (fun t : ℝ => (1 - t) *
        (t ^ (j + 1) - ∑ k : Fin (j + 1), t ^ k.val * c k) * t ^ i.val) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  calc
    (∫ t : ℝ, (1 - t) *
      (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
      ∂(volume.restrict (Ioo 0 1))) =
      ∫ t : ℝ, ∑ m : Fin (j + 1), q.coeff m.val *
        ((1 - t) * (t ^ (j + 1) -
          ∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val)
      ∂(volume.restrict (Ioo 0 1)) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change (1 - t) *
          (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t = _
        rw [lowDegree_eval_fin j q hq t, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring
    _ = ∑ m : Fin (j + 1), q.coeff m.val *
          (∫ t : ℝ, (1 - t) *
            (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val
            ∂(volume.restrict (Ioo 0 1))) := by
      rw [integral_finsetSum Finset.univ]
      · simp_rw [integral_const_mul]
      · intro m _
        exact (hint m).const_mul _
    _ = 0 := by simp [h]

theorem heatRightRadauOrthogonalCoeff_existsUnique (j : ℕ) :
    ∃! c : Fin (j + 1) → ℝ,
      ∀ q : ℝ[X], q.natDegree ≤ j →
        (∫ t : ℝ, (1 - t) *
          (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
          ∂(volume.restrict (Ioo 0 1))) = 0 := by
  obtain ⟨c, hc, huniq⟩ := heatRightRadauOrthogonalCoeffs_existsUnique_internal j
  refine ⟨c, weightedMoment_monomials_to_all j c hc, ?_⟩
  intro d hd
  apply huniq
  intro m
  have hq : (X ^ m.val : ℝ[X]).natDegree ≤ j := by
    simpa only [natDegree_X_pow] using Nat.le_of_lt_succ m.isLt
  simpa only [eval_pow, eval_X] using hd (X ^ m.val) hq

end SpaceTimeOptimality.Optimality.Provider
