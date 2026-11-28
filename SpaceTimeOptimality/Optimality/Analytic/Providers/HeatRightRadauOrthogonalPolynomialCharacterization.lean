module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalPolynomialInternal
public import Mathlib.Topology.Algebra.Polynomial

/-! Provider proof of the complete monic right-Radau interior-factor characterization. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality.Provider

private theorem low_degree_eval_fin (j : ℕ) (q : ℝ[X])
    (hq : q.natDegree ≤ j) (t : ℝ) :
    q.eval t = ∑ i : Fin (j + 1), q.coeff i.val * t ^ i.val := by
  have hlt : q.natDegree < j + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hlt]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem monic_repr_fin (j : ℕ) (p : ℝ[X])
    (hp : p.Monic) (hd : p.natDegree = j + 1) :
    p = X ^ (j + 1) -
      ∑ i : Fin (j + 1), C (-p.coeff i.val) * X ^ i.val := by
  have h := hp.as_sum
  rw [hd] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [map_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add] using h

private theorem monomial_orthogonal_implies_all
    (j : ℕ) (p : ℝ[X])
    (h : ∀ m : Fin (j + 1),
      (∫ t : ℝ, (1 - t) * p.eval t * t ^ m.val
        ∂(volume.restrict (Ioo 0 1))) = 0)
    (q : ℝ[X]) (hq : q.natDegree ≤ j) :
    (∫ t : ℝ, (1 - t) * p.eval t * q.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0 := by
  have hint (i : Fin (j + 1)) :
      Integrable (fun t : ℝ => (1 - t) * p.eval t * t ^ i.val)
        (volume.restrict (Ioo 0 1)) := by
    have hcont : Continuous (fun t : ℝ => (1 - t) * p.eval t * t ^ i.val) := by
      fun_prop
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  calc
    (∫ t : ℝ, (1 - t) * p.eval t * q.eval t
      ∂(volume.restrict (Ioo 0 1))) =
      ∫ t : ℝ, ∑ i : Fin (j + 1),
        q.coeff i.val * ((1 - t) * p.eval t * t ^ i.val)
      ∂(volume.restrict (Ioo 0 1)) := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change (1 - t) * p.eval t * q.eval t =
          ∑ i : Fin (j + 1), q.coeff i.val * ((1 - t) * p.eval t * t ^ i.val)
        rw [low_degree_eval_fin j q hq t, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i : Fin (j + 1), q.coeff i.val *
          (∫ t : ℝ, (1 - t) * p.eval t * t ^ i.val
            ∂(volume.restrict (Ioo 0 1))) := by
      rw [integral_finsetSum Finset.univ]
      · simp_rw [integral_const_mul]
      · intro i _
        exact (hint i).const_mul _
    _ = 0 := by simp [h]

private theorem monic_orthogonal_unique
    (j : ℕ) (p : ℝ[X])
    (hp : p.Monic) (hd : p.natDegree = j + 1)
    (ho : ∀ q : ℝ[X], q.natDegree ≤ j →
      (∫ t : ℝ, (1 - t) * p.eval t * q.eval t
        ∂(volume.restrict (Ioo 0 1))) = 0) :
    p = heatRightRadauOrthogonalPolynomial_internal j := by
  let c : Fin (j + 1) → ℝ := fun i => -p.coeff i.val
  have hrepr : p = X ^ (j + 1) -
      ∑ i : Fin (j + 1), C (c i) * X ^ i.val := by
    exact monic_repr_fin j p hp hd
  have heval (t : ℝ) :
      p.eval t = t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i := by
    rw [hrepr]
    simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hc : ∀ q : ℝ[X], q.natDegree ≤ j →
      (∫ t : ℝ, (1 - t) *
        (t ^ (j + 1) - ∑ i : Fin (j + 1), t ^ i.val * c i) * q.eval t
        ∂(volume.restrict (Ioo 0 1))) = 0 := by
    intro q hq
    simpa only [heval] using ho q hq
  have hc_eq : c = heatRightRadauOrthogonalCoeff_internal j := by
    exact (heatRightRadauOrthogonalCoeff_iff j c).mp hc
  calc
    p = X ^ (j + 1) - ∑ i : Fin (j + 1), C (c i) * X ^ i.val := hrepr
    _ = heatRightRadauOrthogonalPolynomial_internal j := by
      simp [heatRightRadauOrthogonalPolynomial_internal, hc_eq]

theorem heatRightRadauOrthogonalPolynomial_characterization
    (j : ℕ) (p : ℝ[X]) :
    p = heatRightRadauOrthogonalPolynomial_internal j ↔
      p.Monic ∧ p.natDegree = j + 1 ∧
        ∀ q : ℝ[X], q.natDegree ≤ j →
          (∫ t : ℝ, (1 - t) * p.eval t * q.eval t
            ∂(volume.restrict (Ioo 0 1))) = 0 := by
  constructor
  · intro h
    subst p
    refine ⟨heatRightRadauOrthogonalPolynomial_monic_internal j,
      heatRightRadauOrthogonalPolynomial_degree_internal j, ?_⟩
    exact monomial_orthogonal_implies_all j _
      (heatRightRadauOrthogonalPolynomial_orthogonal_internal j)
  · rintro ⟨hm, hd, ho⟩
    exact monic_orthogonal_unique j p hm hd ho

end SpaceTimeOptimality.Optimality.Provider
