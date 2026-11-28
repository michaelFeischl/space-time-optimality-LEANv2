module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSimplexPolynomialMemLpInternal

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Evaluate a multivariate polynomial in physical coordinates as an L²
class on the actual simplex cell. -/
noncomputable def heatSimplexPolynomialEvalLpInternal (n : ℕ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] Lp ℝ 2 (volume.restrict s.closedInterior) where
  toFun q := (heatSimplexPolynomial_memLp_internal n s q).toLp _
  map_add' q r := by
    apply Lp.ext
    filter_upwards [(heatSimplexPolynomial_memLp_internal n s (q+r)).coeFn_toLp,
      (heatSimplexPolynomial_memLp_internal n s q).coeFn_toLp,
      (heatSimplexPolynomial_memLp_internal n s r).coeFn_toLp,
      Lp.coeFn_add ((heatSimplexPolynomial_memLp_internal n s q).toLp _)
        ((heatSimplexPolynomial_memLp_internal n s r).toLp _)] with x h hq hr ha
    exact h.trans (by rw [MvPolynomial.eval_add,ha,Pi.add_apply,hq,hr])
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(heatSimplexPolynomial_memLp_internal n s (c • q)).coeFn_toLp,
      (heatSimplexPolynomial_memLp_internal n s q).coeFn_toLp,
      Lp.coeFn_smul c ((heatSimplexPolynomial_memLp_internal n s q).toLp _)] with x h hq hc
    exact h.trans (by
      rw [RingHom.id_apply, MvPolynomial.smul_eval, hc, Pi.smul_apply, hq,
        smul_eq_mul])

end SpaceTimeOptimality.Optimality
