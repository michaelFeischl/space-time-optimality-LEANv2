module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauWeightedMomentInternal

/-!
# Unique coefficients of the monic right-Radau weighted orthogonal polynomial
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem heatRightRadauTargetMoment_integrable_internal
    (j : ℕ) (m : Fin (j + 1)) :
    Integrable (fun t : ℝ => (1 - t) * t ^ (j + 1) * t ^ m.val)
      (volume.restrict (Ioo 0 1)) := by
  have hcont : Continuous (fun t : ℝ => (1 - t) * t ^ (j + 1) * t ^ m.val) := by
    fun_prop
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self

private theorem heatRightRadau_orthogonal_iff_moment_internal
    (j : ℕ) (c : Fin (j + 1) → ℝ) (m : Fin (j + 1)) :
    (∫ t : ℝ, (1 - t) *
      (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val
      ∂(volume.restrict (Ioo 0 1))) = 0 ↔
      heatRightRadauWeightedMomentLinear_internal j c m =
        (∫ t : ℝ, (1 - t) * t ^ (j + 1) * t ^ m.val
          ∂(volume.restrict (Ioo 0 1))) := by
  have hp (t : ℝ) :
      (1 - t) *
        (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val =
          (1 - t) * t ^ (j + 1) * t ^ m.val -
            (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val := by
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hp),
    integral_sub (heatRightRadauTargetMoment_integrable_internal j m)]
  · dsimp [heatRightRadauWeightedMomentLinear_internal]
    constructor <;> intro h <;> linarith
  · exact heatRightRadauMoment_integrable_internal j c m

/-- Unique finite coefficients solving the weighted monic orthogonality
conditions through degree `j`. The resulting polynomial has formal top
monomial `X^(j+1)`; root order is a separate theorem. -/
theorem heatRightRadauOrthogonalCoeffs_existsUnique_internal (j : ℕ) :
    ∃! c : Fin (j + 1) → ℝ,
      ∀ m : Fin (j + 1),
        (∫ t : ℝ, (1 - t) *
          (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val
          ∂(volume.restrict (Ioo 0 1))) = 0 := by
  let b : Fin (j + 1) → ℝ := fun m =>
    ∫ t : ℝ, (1 - t) * t ^ (j + 1) * t ^ m.val
      ∂(volume.restrict (Ioo 0 1))
  obtain ⟨c, hc, huniq⟩ := heatRightRadauWeightedMoment_existsUnique_internal j b
  refine ⟨c, ?_, ?_⟩
  · intro m
    exact (heatRightRadau_orthogonal_iff_moment_internal j c m).mpr
      (congrFun hc m)
  · intro d hd
    apply huniq
    funext m
    exact (heatRightRadau_orthogonal_iff_moment_internal j d m).mp (hd m)

end SpaceTimeOptimality.Optimality
