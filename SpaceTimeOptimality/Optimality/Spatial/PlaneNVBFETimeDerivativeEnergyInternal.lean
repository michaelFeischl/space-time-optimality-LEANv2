module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTimePolynomialInverseInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances

/-! Spatial duality and temporal inverse on the actual source slab space. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)

/-- The actual H-valued time derivative, with its physical time-step
factor, is bounded by the two true graph-energy components. -/
theorem planeNVBFETimeDerivative_graphEnergy_internal :
    let U := PolynomialModule.map ℝ (planeNVBConformingFESubmoduleInternal p (M i)).subtype B.val
    let D := heatPolynomialModuleDerivativeInternal U
    let H := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp H
    let b := I.cut i.castSucc
    let c := I.cut i.succ
    let hab := I.cut_strictMono i.castSucc_lt_succ
    I.slabLength i * ‖H.compLp (heatPolynomialModule_evalLp_Ioc_internal b c hab D)‖^2 ≤
      ((∫ t in b..c,‖J (PolynomialModule.eval t D)‖^2) +
        heatTemporalInverseSquaredConstantInternal k.val *
          ∫ t in b..c,‖PolynomialModule.eval t U‖^2)/2 := by
  intro U D H J b c hab
  have degree (n : ℕ) (hn : k.val<n) : U.coeff n=0 := by
    change (planeNVBConformingFESubmoduleInternal p (M i)).subtype (B.val.coeff n)=0
    rw [B.property.1 n hn,map_zero]
  rw [oneDimDirichletPolynomial_compLp_sq_internal]
  exact heatSpatialH10Polynomial_derivative_graph_energy_internal
    ⟨2,Nat.zero_lt_succ 1⟩ Ω b c hab k.val U degree

/-- The real spatial gradient realizes exactly the V-valued polynomial
energy, including on arbitrary differences of source slab trials. -/
theorem planeNVBFEGradient_polynomialLp_norm_internal :
    let U := PolynomialModule.map ℝ (planeNVBConformingFESubmoduleInternal p (M i)).subtype B.val
    let G := spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let b := I.cut i.castSucc
    let c := I.cut i.succ
    let hab := I.cut_strictMono i.castSucc_lt_succ
    ‖heatPolynomialModule_evalLp_Ioc_internal b c hab (PolynomialModule.map ℝ G U)‖ =
      ‖heatPolynomialModule_evalLp_Ioc_internal b c hab U‖ := by
  intro U G b c hab
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [oneDimDirichletPolynomial_evalLp_sq_internal,oneDimDirichletPolynomial_evalLp_sq_internal]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show PolynomialModule.eval t (PolynomialModule.map ℝ G U)=G (PolynomialModule.eval t U)
    from PolynomialModule.eval_map ℝ G U t]
  exact congrArg (·^2) (spatialH10_norm_eq_gradientNorm ⟨2,Nat.zero_lt_succ 1⟩ Ω
    (PolynomialModule.eval t U)).symm

end SpaceTimeOptimality.Optimality
