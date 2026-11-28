module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationNestedProjectorsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationReverseCFLInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentLeftEndpointInternal

/-! Control the two actual endpoint join discrepancies in the spatial
energy norm and their difference in the physical pivot dual norm. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain

private theorem two_endpoint_energy (a b C K E : ℝ) (hab : a≤b) (l r eL eR : ℝ)
    (hl0 : 0≤l) (hr0 : 0≤r) (hl : l≤C*eL) (hr : r≤C*eR)
    (heL : (b-a)*eL^2≤K*E) (heR : (b-a)*eR^2≤K*E) :
    (b-a)*(l^2+r^2)≤2*C^2*K*E := by
  have h (x e : ℝ) (hx : 0≤x) (hy : x≤C*e) (he : (b-a)*e^2≤K*E) :
      (b-a)*x^2≤C^2*(K*E) := by
    have hp := pow_le_pow_left₀ hx hy 2
    rw [mul_pow] at hp
    exact ((mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hab)).trans_eq (by ring : (b-a)*(C^2*e^2)=C^2*((b-a)*e^2))).trans
      (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [mul_add]
  exact (add_le_add (h l eL hl0 hl heL) (h r eR hr0 hr heR)).trans_eq (by ring)

/-- Both endpoint corrections are the differences between the true
join projection and the core projection of the same polynomial endpoint.
Their difference has exactly the orthogonality needed for the dual gain. -/
theorem OneDimForestMesh.dirichletCoreEndpoint_energy_internal
    (M Nₗ Nᵣ : OneDimForestMesh D roots) (hl : M.Refines Nₗ) (hr : M.Refines Nᵣ)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (a b : ℝ) (hab : a<b) (hf : (OneDimUniformFloor.mesh D roots gStar Cg Cr ⟨b-a,sub_pos.mpr hab⟩).Refines M)
    (C : ℝ) (hsₗ : ∀ z : V,‖oneDimSpatialH10Projection D roots p Nₗ z‖≤C*‖z‖)
    (hsᵣ : ∀ z : V,‖oneDimSpatialH10Projection D roots p Nᵣ z‖≤C*‖z‖)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k<n → W.coeff n=0) :
    let P := M.dirichletSpatialProjectorLinearInternal p
    let E := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) W
    let dL := Nₗ.dirichletSpatialProjectorLinearInternal p (PolynomialModule.eval a W)-P (PolynomialModule.eval a W)
    let dR := Nᵣ.dirichletSpatialProjectorLinearInternal p (PolynomialModule.eval b W)-P (PolynomialModule.eval b W)
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    (b-a)*(‖dL‖^2+‖dR‖^2)≤2*C^2*((k:ℝ)+1)^2*‖heatPolynomialModule_evalLp_Ioc_internal a b hab E‖^2 ∧
      ‖J (dR-dL)‖≤4*Cr.val*(b-a)*‖dR-dL‖ := by
  intro P E dL dR J
  obtain ⟨hPl,hL⟩ := dirichletEndpointDiscrepancy_internal hl p C hsₗ (PolynomialModule.eval a W)
  obtain ⟨hPr,hR⟩ := dirichletEndpointDiscrepancy_internal hr p C hsᵣ (PolynomialModule.eval b W)
  have hdeg (n) (hn : k<n) : E.coeff n=0 := by
    change W.coeff n-P (W.coeff n)=0
    rw [hW n hn,map_zero,sub_zero]
  have he (t : ℝ) : PolynomialModule.eval t E=PolynomialModule.eval t W-P (PolynomialModule.eval t W) :=
    PolynomialModule.eval_map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) W t
  constructor
  · apply two_endpoint_energy a b C (((k:ℝ)+1)^2) _ hab.le ‖dL‖ ‖dR‖
      ‖PolynomialModule.eval a E‖ ‖PolynomialModule.eval b E‖ (norm_nonneg _) (norm_nonneg _)
    · simpa only [he] using hL
    · simpa only [he] using hR
    · exact heatPolynomialModule_left_norm_sq_le_internal a b hab k E hdeg
    · exact heatPolynomialModule_endpoint_norm_sq_le_internal a b hab k E hdeg
  · let H := Real.sqrt (Cr.val*(b-a))
    have hs : 0≤Cr.val*(b-a) := mul_nonneg Cr.property.le (sub_nonneg.mpr hab.le)
    have hzero : P (dR-dL)=0 := by rw [map_sub,hPr,hPl,sub_zero]
    have h := M.dirichletProjectorKernel_pivot_le_internal p (2*H) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (M.exists_fe_value_approximation_internal p H (Real.sqrt_nonneg _)
        (M.cell_width_le_reverseCFL_of_floor_internal gStar Cg Cr ⟨b-a,sub_pos.mpr hab⟩ hf)) (dR-dL) hzero
    have hh : (2*H)^2=4*Cr.val*(b-a) := by dsimp only [H]; rw [mul_pow,Real.sq_sqrt hs]; ring
    rw [hh] at h
    exact h

end SpaceTimeOptimality.Optimality
