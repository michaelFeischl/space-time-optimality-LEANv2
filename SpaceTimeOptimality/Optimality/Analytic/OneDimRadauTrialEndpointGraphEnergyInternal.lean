module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal

/-! Sharp endpoint trace weights for the spatial value and physical time derivative of an
actual Radau trial, summed in its ambient parabolic graph energy. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The squared right-endpoint trace with weight |I|/(k+1)² is bounded by the
physical integral of the Hilbert polynomial. -/
theorem heatPolynomialModule_weighted_endpoint_le_interval_internal
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (hab : a < b) (k : ℕ) (F : PolynomialModule ℝ Z)
    (hF : ∀ n, k<n → F.coeff n = 0) :
    (b-a)/((k:ℝ)+1)^2 * ‖PolynomialModule.eval b F‖^2 ≤
      ∫ t in a..b, ‖PolynomialModule.eval t F‖^2 := by
  have h := heatPolynomialModule_endpoint_norm_sq_le_internal a b hab k F hF
  have hnorm : ‖heatPolynomialModule_evalLp_Ioc_internal a b hab F‖^2 =
      ∫ t in a..b, ‖PolynomialModule.eval t F‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal F a b hab).coeFn_toLp] with t ht
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun v : Z => ‖v‖^2) ht
  rw [← hnorm,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < ((k:ℝ)+1)^2)).mpr
  exact h.trans_eq (mul_comm _ _)

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (T : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)

/-- The reduced-endpoint term for one physical time derivative, after extracting one
factor |I| from the reverse-CFL spatial weight. -/
theorem oneDimRadauTrial_endpointHDerivative_le_slab_internal (i : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let V := spatialH10ValueContinuousInternal ⟨1,by decide⟩ domain.openDomain
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    let D := heatPolynomialModuleDerivativeInternal P
    Q.time.slabLength i^2 / ((k.val:ℝ)+1)^2 * ‖V (PolynomialModule.eval (Q.time.cut i.succ) D)‖^2 ≤
      Q.time.slabLength i * ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, ‖V (PolynomialModule.eval t D)‖^2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro V P D
  let F := PolynomialModule.map ℝ V.toLinearMap D
  have hp := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1.1
  have hf (n : ℕ) (hn : k.val < n) : F.coeff n = 0 := by
    change V (D.coeff n) = 0
    rw [show D.coeff n = 0 from heatPolynomialModuleDerivative_coeff_eq_zero P k.val (fun m hm => hp m (by omega)) n hn,map_zero]
  have he (t : ℝ) : PolynomialModule.eval t F = V (PolynomialModule.eval t D) :=
    PolynomialModule.eval_map ℝ V.toLinearMap D t
  have h := heatPolynomialModule_weighted_endpoint_le_interval_internal (Q.time.cut i.castSucc) (Q.time.cut i.succ)
    (Q.time.cut_strictMono i.castSucc_lt_succ) k.val F hf
  simp only [he] at h
  calc
    _ = Q.time.slabLength i * (Q.time.slabLength i / ((k.val:ℝ)+1)^2 *
      ‖V (PolynomialModule.eval (Q.time.cut i.succ) D)‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (Q.time.cut_strictMono i.castSucc_lt_succ).le)

/-- Summing the true outgoing endpoint derivatives on all physical slabs is controlled
by the ambient graph energy of the same trial. -/
theorem oneDimRadauTrial_weightedEndpointHDerivative_le_ambientX_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {j : ℕ // 0 < j} := ⟨1,by decide⟩
    let V := spatialH10ValueContinuousInternal n domain.openDomain
    let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k u
    (∑ i, Q.time.slabLength i^2 / ((k.val:ℝ)+1)^2 *
      ‖V (PolynomialModule.eval (Q.time.cut i.succ) (heatPolynomialModuleDerivativeInternal (P i)))‖^2) ≤
      max 1 (heatTemporalInverseSquaredConstantInternal k.val) / 2 * heatAmbientXSourceEnergyInternal n domain.openDomain T x := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n V P x
  exact (Finset.sum_le_sum (fun i _ => oneDimRadauTrial_endpointHDerivative_le_slab_internal domain roots T Q p k u i)).trans
    (oneDimRadauTrial_weightedHDerivative_le_ambientX_internal domain roots T Q p k u)

/-- The sum of the endpoint spatial energies with the physical trace weights
is bounded by the graph energy with unit constant. -/
theorem oneDimRadauTrial_weightedEndpointSpatial_le_ambientX_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {j : ℕ // 0 < j} := ⟨1,by decide⟩
    let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k u
    (∑ i, Q.time.slabLength i / ((k.val:ℝ)+1)^2 * ‖PolynomialModule.eval (Q.time.cut i.succ) (P i)‖^2) ≤
      heatAmbientXSourceEnergyInternal n domain.openDomain T x := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n P x
  have hloc (i : Fin Q.time.slabCount) := heatPolynomialModule_weighted_endpoint_le_interval_internal
    (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ) k.val (P i)
    (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k u i).choose_spec.1.1
  apply (Finset.sum_le_sum (fun i _ => hloc i)).trans
  rw [oneDimRadauTrialAmbientX_energy_eq_internal]
  have hn (i : Fin Q.time.slabCount) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) :
      0 ≤ ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, f t :=
    intervalIntegral.integral_nonneg (Q.time.cut_strictMono i.castSucc_lt_succ).le fun t _ => hf t
  exact (le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => hn i _ (fun _ => sq_nonneg _)))).trans
    (le_add_of_nonneg_right (sq_nonneg _))

end SpaceTimeOptimality.Optimality
