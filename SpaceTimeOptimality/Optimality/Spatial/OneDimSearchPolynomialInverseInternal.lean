module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLegendreEndpointKernelInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Transport scalar polynomial energies between the physical one-dimensional
Euclidean cell and the real interval used by the endpoint kernel. -/

public section

open MeasureTheory Set Polynomial
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private def spatialLineEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
    (MeasurableEquiv.toLp 2 ((Fin 1) → ℝ))

private theorem spatialLineEquiv_apply (t : ℝ) :
    spatialLineEquiv t = (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) := by
  ext i
  fin_cases i
  rfl

private theorem spatialLineEquiv_preserving :
    MeasurePreserving spatialLineEquiv volume volume := by
  exact (PiLp.volume_preserving_toLp (ι := Fin 1)).comp
    (volume_preserving_funUnique (Fin 1) ℝ).symm

/-- Integration of a scalar polynomial on a physical one-dimensional cell is
the same as integration in its real coordinate. -/
theorem SpatialInterval.polynomial_sq_integral_closedCell_eq_interval
    (T : SpatialInterval) (q : ℝ[X]) :
    (∫ x in T.oneDimClosedCell, (q.eval (x 0)) ^ 2 ∂volume) =
      ∫ t in T.left..T.right, (q.eval t) ^ 2 := by
  have hpre : spatialLineEquiv ⁻¹' T.oneDimClosedCell = Icc T.left T.right := by
    ext t
    simp [SpatialInterval.oneDimClosedCell, spatialLineEquiv_apply, EuclideanSpace.single]
  have h := spatialLineEquiv_preserving.setIntegral_preimage_emb
    spatialLineEquiv.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 1) => (q.eval (x 0)) ^ 2)
    T.oneDimClosedCell
  rw [hpre] at h
  simp [spatialLineEquiv_apply, EuclideanSpace.single] at h
  rw [intervalIntegral.integral_of_le T.left_lt_right.le,
    ← integral_Icc_eq_integral_Ioc]
  exact h.symm

private theorem scalarPolynomial_eval (q : ℝ[X]) (t : ℝ) :
    PolynomialModule.eval t (PolynomialModule.equivPolynomial.symm q) = q.eval t := by
  let P : PolynomialModule ℝ ℝ := PolynomialModule.equivPolynomial.symm q
  have h : (PolynomialModule.equivPolynomial P).eval t = PolynomialModule.eval t P := by
    simp only [Polynomial.eval_eq_sum, PolynomialModule.eval]
    change P.coeff.sum (fun e a => a * t ^ e) = P.coeff.sum (fun e a => t ^ e • a)
    simp [smul_eq_mul, mul_comm]
  simpa [P] using h.symm

private theorem scalarPolynomial_evalLp_norm_sq (a b : ℝ) (hab : a < b) (q : ℝ[X]) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab
      (PolynomialModule.equivPolynomial.symm q)‖ ^ 2 =
      ∫ t in a..b, (q.eval t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal
    (PolynomialModule.equivPolynomial.symm q) a b hab).coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq]
  have ht' : (heatPolynomialModule_evalLp_Ioc_internal a b hab
      (PolynomialModule.equivPolynomial.symm q) : ℝ → ℝ) t =
      PolynomialModule.eval t (PolynomialModule.equivPolynomial.symm q) := by
    simpa only [heatPolynomialModule_evalLp_Ioc_internal] using ht
  rw [ht', scalarPolynomial_eval, Real.norm_eq_abs, sq_abs]

private theorem scalarModule_evalLp_norm_sq (a b : ℝ) (hab : a < b)
    (P : PolynomialModule ℝ ℝ) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab P‖ ^ 2 =
      ∫ t in a..b, (PolynomialModule.eval t P) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp]
    with t ht
  rw [real_inner_self_eq_norm_sq]
  have ht' : (heatPolynomialModule_evalLp_Ioc_internal a b hab P : ℝ → ℝ) t =
      PolynomialModule.eval t P := by
    simpa only [heatPolynomialModule_evalLp_Ioc_internal] using ht
  rw [ht', Real.norm_eq_abs, sq_abs]

private theorem scalarPolynomial_derivative_eval (q : ℝ[X]) (t : ℝ) :
    PolynomialModule.eval t
      (heatPolynomialModuleDerivativeInternal (PolynomialModule.equivPolynomial.symm q)) =
      q.derivative.eval t := by
  let P : PolynomialModule ℝ ℝ := PolynomialModule.equivPolynomial.symm q
  have hfun : (fun s : ℝ => PolynomialModule.eval s P) = (fun s => q.eval s) := by
    funext s
    exact scalarPolynomial_eval q s
  have h := heatPolynomialModule_hasDerivAt_eval_internal P t
  rw [hfun] at h
  exact h.unique (q.hasDerivAt t)

/-- The degree-only right endpoint trace bound for the actual Euclidean cell
energy. The cell length, rather than its absolute location, is the only
geometric factor. -/
theorem SpatialInterval.polynomial_right_trace_sq_le_cell_energy
    (T : SpatialInterval) (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (T.right - T.left) * (q.eval T.right) ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 *
        ∫ x in T.oneDimClosedCell, (q.eval (x 0)) ^ 2 ∂volume := by
  let P : PolynomialModule ℝ ℝ := PolynomialModule.equivPolynomial.symm q
  have hp : ∀ n, k < n → P.coeff n = 0 := by
    intro n hn
    change q.coeff n = 0
    exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hn)
  have h := heatPolynomialModule_endpoint_norm_sq_le_internal
    T.left T.right T.left_lt_right k P hp
  rw [scalarPolynomial_eval, Real.norm_eq_abs, sq_abs,
    scalarPolynomial_evalLp_norm_sq,
    ← T.polynomial_sq_integral_closedCell_eq_interval] at h
  exact h

/-- The matching left endpoint trace bound, obtained by reflecting the
physical cell. -/
theorem SpatialInterval.polynomial_left_trace_sq_le_cell_energy
    (T : SpatialInterval) (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (T.right - T.left) * (q.eval T.left) ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 *
        ∫ x in T.oneDimClosedCell, (q.eval (x 0)) ^ 2 ∂volume := by
  let S : SpatialInterval := ⟨-T.right, -T.left, neg_lt_neg T.left_lt_right⟩
  let r : ℝ[X] := q.comp (C (-1) * X)
  have hr : r.natDegree ≤ k := by
    change (q.comp (C (-1) * X)).natDegree ≤ k
    simpa [natDegree_comp] using hq
  have h := S.polynomial_right_trace_sq_le_cell_energy k r hr
  rw [S.polynomial_sq_integral_closedCell_eq_interval] at h
  have hval (t : ℝ) : r.eval t = q.eval (-t) := by
    simp [r]
  simp_rw [hval] at h
  change ((-T.left) - (-T.right)) * (q.eval (-(-T.left))) ^ 2 ≤
    ((k : ℝ) + 1) ^ 2 *
      (∫ t in -T.right..-T.left, (q.eval (-t)) ^ 2) at h
  have hreflect : (∫ t in -T.right..-T.left, (q.eval (-t)) ^ 2) =
      ∫ t in T.left..T.right, (q.eval t) ^ 2 := by
    simpa using (intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => (q.eval t) ^ 2) (a := -T.right) (b := -T.left))
  rw [hreflect] at h
  rw [T.polynomial_sq_integral_closedCell_eq_interval]
  convert h using 1 <;> ring

/-- Uniform degree-only physical cell inverse estimate for the scalar
polynomial derivative. The constant is independent of the cell length and
location. -/
theorem SpatialInterval.polynomial_derivative_sq_integral_le_cell_energy
    (T : SpatialInterval) (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) :
    (T.right - T.left) ^ 2 *
        (∫ x in T.oneDimClosedCell, (q.derivative.eval (x 0)) ^ 2 ∂volume) ≤
      heatTemporalInverseSquaredConstantInternal k *
        (∫ x in T.oneDimClosedCell, (q.eval (x 0)) ^ 2 ∂volume) := by
  let P : PolynomialModule ℝ ℝ := PolynomialModule.equivPolynomial.symm q
  have hp : ∀ n, k < n → P.coeff n = 0 := by
    intro n hn
    change q.coeff n = 0
    exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hn)
  have h := heatPolynomialModule_derivative_L2_inverse_internal
    T.left T.right T.left_lt_right k P hp
  rw [scalarModule_evalLp_norm_sq, scalarModule_evalLp_norm_sq] at h
  change (T.right - T.left) ^ 2 *
      (∫ t in T.left..T.right,
        (PolynomialModule.eval t
          (heatPolynomialModuleDerivativeInternal (PolynomialModule.equivPolynomial.symm q))) ^ 2) ≤
      heatTemporalInverseSquaredConstantInternal k *
        (∫ t in T.left..T.right,
          (PolynomialModule.eval t (PolynomialModule.equivPolynomial.symm q)) ^ 2) at h
  simp_rw [scalarPolynomial_eval q, scalarPolynomial_derivative_eval q] at h
  rw [T.polynomial_sq_integral_closedCell_eq_interval,
    T.polynomial_sq_integral_closedCell_eq_interval]
  exact h

/-- Abstract endpoint-representer bound behind the two-cell neighbor-ratio
argument. Here `F` is actual endpoint evaluation on a finite-element subspace,
`q` is the projection of an endpoint kernel, and `v` is its nodal hat. This
lemma introduces no source-level assumption: the displayed identity is the
local projection equation to be discharged by the eventual spatial consumer. -/
theorem endpoint_representer_hat_lower_internal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L ε : ℝ) (hL : 0 < L) (q v : H) (F : H →ₗ[ℝ] ℝ)
    (hrep : ∀ w : H, ⟪q, w⟫_ℝ = L * F w)
    (hFv : F v = 1)
    (hvnorm : ‖v‖ ^ 2 = (L + ε) / 3) :
    3 * L ≤ (L + ε) * F q := by
  have hqq : ‖q‖ ^ 2 = L * F q := by
    simpa only [real_inner_self_eq_norm_sq] using hrep q
  have hqv : ⟪q, v⟫_ℝ = L := by simpa [hFv] using hrep v
  have hc : L ≤ ‖q‖ * ‖v‖ := hqv ▸ real_inner_le_norm q v
  have hs := pow_le_pow_left₀ hL.le hc 2
  rw [mul_pow, hqq, hvnorm] at hs
  have hscaled : L * (3 * L) ≤ L * ((L + ε) * F q) := by
    nlinarith [hs]
  exact le_of_mul_le_mul_left hscaled hL

/-- The quantitative final step of the neighboring-cell argument. The input
`L * y² ≤ D * ε` is exactly what weighted projector stability and the short
cell polynomial trace yield with `D = C_stb² * (p+1)^4`; this helper does not
assert those analytic inputs for an arbitrary mesh. -/
theorem adjacent_ratio_of_endpoint_energy_internal
    (L ε D y : ℝ) (hL : 0 < L) (hε : 0 < ε) (hεL : ε ≤ L)
    (hlower : 3 * L ≤ (L + ε) * y)
    (henergy : L * y ^ 2 ≤ D * ε) :
    L / ε ≤ (4 / 9 : ℝ) * D := by
  have hsum : 0 < L + ε := add_pos hL hε
  have hy : 0 ≤ y := by
    by_contra h
    have hyneg : y < 0 := lt_of_not_ge h
    have := mul_neg_of_pos_of_neg hsum hyneg
    linarith
  have htwo : L + ε ≤ 2 * L := by linarith
  have h3 : 3 * L ≤ (2 * L) * y :=
    hlower.trans (mul_le_mul_of_nonneg_right htwo hy)
  have h3' : L * 3 ≤ L * (2 * y) := by nlinarith [h3]
  have hy15 : (3 / 2 : ℝ) ≤ y := by
    have := le_of_mul_le_mul_left h3' hL
    linarith
  have hySq : (9 / 4 : ℝ) ≤ y ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hy15 2
    norm_num at h ⊢
    exact h
  have hsq : (9 / 4 : ℝ) * L ≤ L * y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hySq hL.le]
  have hmain : (9 / 4 : ℝ) * L ≤ D * ε := hsq.trans henergy
  apply (div_le_iff₀ hε).2
  nlinarith [hmain]

end SpaceTimeOptimality.Optimality
