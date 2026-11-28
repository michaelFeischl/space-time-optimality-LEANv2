module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialProjectionInternal

/-!
# Unique polynomial representative of the actual temporal L² projection
-/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Orthogonal projection onto the closed degree-`≤j` time-polynomial
subspace has exactly one finite vector of spatial `L²` coefficients.
Its polynomial is the continuous representative used at future Radau nodes. -/
theorem heatTemporalPolynomial_projection_rep_existsUnique_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (j : ℕ) (a b : ℝ) (hab : a < b)
    (g : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo a b))) :
    ∃! c : Fin (j + 1) → SpatialL2 n Ω,
      (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b =
        heatTemporalPolynomial_orthogonalProjection_internal n Ω j a b hab g := by
  letI : InnerProductSpace ℝ (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  letI : CompleteSpace (SpatialL2 n Ω) := by
    unfold SpatialL2
    infer_instance
  let K := heatTemporalPolynomial_closedSubmodule_internal n Ω j a b hab
  have hmem : heatTemporalPolynomial_orthogonalProjection_internal n Ω j a b hab g ∈ K := by
    change K.starProjection g ∈ K
    exact K.starProjection_apply_mem g
  change heatTemporalPolynomial_orthogonalProjection_internal n Ω j a b hab g ∈
    (heatTemporalPolynomial_coeffEvalLinear_internal n Ω j a b).range at hmem
  obtain ⟨c, hc⟩ := hmem
  change (heatTemporalPolynomial_fromCoeffProduct_internal j c).evalLp a b =
    heatTemporalPolynomial_orthogonalProjection_internal n Ω j a b hab g at hc
  refine ⟨c, hc, ?_⟩
  intro d hd
  obtain ⟨δ, _hδ, hLower⟩ :=
    heatTemporalPolynomial_evalLp_lower_norm_internal n Ω j a b hab
  have hsub := heatTemporalPolynomial_evalLp_sub_internal n Ω j a b d c
  have hzero : ‖d - c‖ ≤ 0 := by
    have h := hLower (d - c)
    rw [hsub, hd, hc, sub_self, norm_zero, mul_zero] at h
    exact h
  have heq : d = c := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm hzero (norm_nonneg _)))
  exact heq

end SpaceTimeOptimality.Optimality
