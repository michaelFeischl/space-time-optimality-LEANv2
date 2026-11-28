module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauWeightedGramInternal
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The finite right-Radau weighted moment map
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadauMoment_integrable_internal
    (j : ℕ) (c : Fin (j + 1) → ℝ) (m : Fin (j + 1)) :
    Integrable (fun t : ℝ => (1 - t) *
      (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val)
      (volume.restrict (Ioo 0 1)) := by
  have hcont : Continuous (fun t : ℝ => (1 - t) *
      (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val) := by
    fun_prop
  exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self

/-- The finite weighted moment matrix as a linear map on coefficient vectors. -/
noncomputable def heatRightRadauWeightedMomentLinear_internal (j : ℕ) :
    (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin (j + 1) → ℝ) where
  toFun c m := ∫ t : ℝ, (1 - t) *
    (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val
    ∂(volume.restrict (Ioo 0 1))
  map_add' c d := by
    funext m
    have hp (t : ℝ) :
        (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * (c + d) i) * t ^ m.val =
          (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val +
          (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * d i) * t ^ m.val := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    change (∫ t : ℝ, (1 - t) *
      (∑ i : Fin (j + 1), t ^ i.val * (c + d) i) * t ^ m.val
      ∂(volume.restrict (Ioo 0 1))) = _
    rw [integral_congr_ae (Filter.Eventually.of_forall hp),
      integral_add (heatRightRadauMoment_integrable_internal j c m)
        (heatRightRadauMoment_integrable_internal j d m)]
    rfl
  map_smul' r c := by
    funext m
    have hp (t : ℝ) :
        (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * (r • c) i) * t ^ m.val =
          r * ((1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val) := by
      have hs : (∑ i : Fin (j + 1), t ^ i.val * (r • c) i) =
          r * (∑ i : Fin (j + 1), t ^ i.val * c i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hs]
      ring
    change (∫ t : ℝ, (1 - t) *
      (∑ i : Fin (j + 1), t ^ i.val * (r • c) i) * t ^ m.val
      ∂(volume.restrict (Ioo 0 1))) = _
    rw [integral_congr_ae (Filter.Eventually.of_forall hp), integral_const_mul]
    rfl

/-- The quadratic form of the moment map is precisely the positive weighted
Gram energy. -/
theorem heatRightRadauWeightedMoment_energy_internal
    (j : ℕ) (c : Fin (j + 1) → ℝ) :
    (∫ t : ℝ, (1 - t) *
      (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2
      ∂(volume.restrict (Ioo 0 1))) =
      ∑ m : Fin (j + 1), c m *
        heatRightRadauWeightedMomentLinear_internal j c m := by
  have hp (t : ℝ) :
      (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2 =
        ∑ m : Fin (j + 1), c m *
          ((1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i) * t ^ m.val) := by
    calc
      (1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i) ^ 2 =
          (∑ m : Fin (j + 1), t ^ m.val * c m) *
            ((1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i)) := by ring
      _ = ∑ m : Fin (j + 1),
          (t ^ m.val * c m) *
            ((1 - t) * (∑ i : Fin (j + 1), t ^ i.val * c i)) := by
        rw [Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hp),
    integral_finsetSum Finset.univ]
  · simp_rw [integral_const_mul]
    rfl
  · intro m _
    exact (heatRightRadauMoment_integrable_internal j c m).const_mul (c m)

/-- The weighted moment map is injective because its quadratic form is
strictly positive away from zero. -/
theorem heatRightRadauWeightedMoment_injective_internal (j : ℕ) :
    Function.Injective (heatRightRadauWeightedMomentLinear_internal j) := by
  intro c d hcd
  have hzero : heatRightRadauWeightedMomentLinear_internal j (c - d) = 0 := by
    rw [map_sub, hcd, sub_self]
  by_contra hne
  have hpos := heatRightRadauWeightedGram_pos_internal j (c - d)
    (sub_ne_zero.mpr hne)
  rw [heatRightRadauWeightedMoment_energy_internal] at hpos
  simp [hzero] at hpos

/-- Every weighted moment vector has a unique coefficient preimage. -/
theorem heatRightRadauWeightedMoment_existsUnique_internal
    (j : ℕ) (b : Fin (j + 1) → ℝ) :
    ∃! c : Fin (j + 1) → ℝ,
      heatRightRadauWeightedMomentLinear_internal j c = b := by
  obtain ⟨c, hc⟩ :=
    (heatRightRadauWeightedMomentLinear_internal j).surjective_of_injective
      (heatRightRadauWeightedMoment_injective_internal j) b
  exact ⟨c, hc, fun d hd =>
    heatRightRadauWeightedMoment_injective_internal j (hd.trans hc.symm)⟩

end SpaceTimeOptimality.Optimality
