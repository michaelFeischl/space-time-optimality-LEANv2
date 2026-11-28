module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationDualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal

/-! The time derivative of the actual core projection error in the
physical pivot dual, using reverse CFL and the polynomial inverse bound. -/

public section

open MeasureTheory Set Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- On an actual core forest, for an arbitrary degree-at-most-k
Sobolev-valued time polynomial, the dual time-derivative error is
bounded by the V-valued projection error. The first-order cell-size
coefficient A enters only through A²≤R times the physical slab length. -/
theorem OneDimForestMesh.dirichletCorePolynomialDerivative_le_internal {D : SpatialInterval}
    {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (a b : ℝ) (hab : a<b)
    (C A R : ℝ) (hA : 0≤A) (hR : 0≤R) (hsize : A^2≤R*(b-a))
    (hstab : ∀ u : SpatialH10 n₁ D.openDomain,‖oneDimSpatialH10Projection D roots p M u‖≤C*‖u‖)
    (happrox : ∀ z : SpatialH10 n₁ D.openDomain,∃ v∈oneDimConformingFESpace D roots p M,‖z.value.val-v.value.val‖≤A*‖z‖)
    (W : PolynomialModule ℝ (SpatialH10 n₁ D.openDomain)) (hW : ∀ n,k<n → W.coeff n=0) :
    let L := M.dirichletSpatialProjectorLinearInternal p
    let E := PolynomialModule.map ℝ ((LinearMap.id : SpatialH10 n₁ D.openDomain →ₗ[ℝ] SpatialH10 n₁ D.openDomain)-L) W
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    ‖J.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab (heatPolynomialModuleDerivativeInternal E))‖^2 ≤
      R^2*heatTemporalInverseSquaredConstantInternal k * ‖heatPolynomialModule_evalLp_Ioc_internal a b hab E‖^2 := by
  intro L E J
  let P := L.mkContinuous C hstab
  let V := SpatialH10 n₁ D.openDomain
  have hfix (z : V) : L (L z)=L z := by
    have hz := ((oneDimSpatialH10Projection_iff D roots p M z _).mpr rfl).1
    have hval : (L z).value.val∈oneDimConformingFESpaceL2 D roots p M := ⟨L z,hz,rfl⟩
    exact ((oneDimSpatialH10Projection_iff D roots p M (L z) (L z)).mp
      ⟨hz,(oneDimSpatialL2Projection_apply_of_mem D roots p M _ hval).symm⟩).symm
  have hz (t : ℝ) : P (PolynomialModule.eval t E)=0 := by
    rw [show PolynomialModule.eval t E=_ from PolynomialModule.eval_map ℝ _ W t]
    change L (PolynomialModule.eval t W-L (PolynomialModule.eval t W))=0
    rw [map_sub,hfix,sub_self]
  have hd (t : ℝ) : P (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal E))=0 := by
    have h := P.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal E t)
    change HasDerivAt (fun s => P (PolynomialModule.eval s E)) (P (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal E))) t at h
    rw [funext hz] at h
    exact h.unique (hasDerivAt_const t (0:V))
  have hdeg (n) (hn : k<n) : E.coeff n=0 := by
    change W.coeff n-L (W.coeff n)=0
    rw [hW n hn,map_zero,sub_zero]
  let B := heatPolynomialModule_evalLp_Ioc_internal a b hab (heatPolynomialModuleDerivativeInternal E)
  have hnorm : ‖J.compLp B‖≤(R*(b-a))*‖B‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [J.coeFn_compLp B,(heatPolynomialModule_eval_memLp_Ioc_internal (heatPolynomialModuleDerivativeInternal E) a b hab).coeFn_toLp] with t h1 h2
    rw [h1,show B t=PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal E) from h2]
    exact (M.dirichletProjectorKernel_pivot_le_internal p A hA happrox _ (hd t)).trans
      (mul_le_mul_of_nonneg_right hsize (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,mul_pow,mul_assoc] at h2
  exact h2.trans ((mul_le_mul_of_nonneg_left (heatPolynomialModule_derivative_L2_inverse_internal a b hab k E hdeg)
    (sq_nonneg R)).trans_eq (mul_assoc _ _ _).symm)

end SpaceTimeOptimality.Optimality
