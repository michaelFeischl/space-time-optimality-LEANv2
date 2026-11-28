module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointSelectedMomentsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal

/-! Actual Galerkin orthogonality against the unbroken polynomial-adjoint
tests for the physical weak equation and the selected Radau equations. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Integration of the Gelfand pivot of the physical H load is its L²
inner product with the pivot value of the global test function. -/
theorem heatRadauPolynomialAdjoint_trueLoadPair_internal (n : {d : ℕ // 0<d})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    heatTimeDualPairingInternal n Ω T ((spatialGelfandPivotCLMInternal n Ω).compLp f) v =
      inner ℝ f ((spatialH10ValueContinuousInternal n Ω).compLp v) := by
  let J := spatialGelfandPivotCLMInternal n Ω
  let K := spatialH10ValueContinuousInternal n Ω
  refine (heatTimeDualPairingInternal_eq_integral n Ω T (J.compLp f) v).trans ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [J.coeFn_compLp f,K.coeFn_compLp v] with t hf hv
  refine (heatTimeDualPairingIntegrandInternal_apply n Ω T (J.compLp f) v t).trans ?_
  change (show SpatialH10 n Ω →L[ℝ] ℝ from J.compLp f t) (v t) = inner ℝ (f t) (K.compLp v t)
  rw [hf,hv]
  exact spatialGelfandPivotCLMInternal_apply_apply n Ω (f t) (v t)

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "Trial" => OneDimRadauTrialGlobalLpIntersection domain roots T Q p k
local notation "TestR" => OneDimRadauTestRHS domain roots T Q p k

/-- Every ordinary model test admits a k-uniformly bounded global test with
identical continuous and discrete action. All comparison trials use this
same test and the original, unprojected heat datum. -/
theorem oneDimRadauPolynomialAdjoint_consistency_internal
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val))) (u₀ : SpatialL2 n₁ Ω)
    (u : HeatAmbientXFTCIntersection n₁ Ω T) (hu : OneDimExactWeakHeatSolutionInternal f u₀ u)
    (s : Trial) (hs : oneDimRadauCollocationEquation domain roots T Q p k f u₀ s) (z : TestR) :
    let X := fun w => heatAmbientGraphPointInternal n₁ Ω T (oneDimRadauTrialAmbientX_internal domain roots T Q p k w)
    let B := heatAmbientGraphBilinearInternal n₁ Ω T
    ∃ v : Lp (SpatialH10 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val)),
      ‖v‖ ≤ heatRadauAdjointOperatorBoundInternal (k.val-2)*‖z.val‖ ∧
      (∀ w : Trial, oneDimOrdinaryRadauResidualInternal Q p k w z = B (X w) v) ∧
      B (X s) v = B (heatAmbientGraphPointInternal n₁ Ω T u) v := by
  intro X B
  obtain ⟨v,hv,hC,hf⟩ := oneDimRadauPolynomialAdjoint_model_internal Q p k z
  have hw (w : Trial) := oneDimRadauPolynomialAdjoint_graphForm_internal Q p k w z v hv
  refine ⟨v,hC,hw,?_⟩
  exact (hw s).symm.trans ((oneDimRadauPolynomialAdjoint_ordinary_moment_internal Q p k f u₀ s hs z).trans
    ((hf f).trans ((heatRadauPolynomialAdjoint_trueLoadPair_internal n₁ Ω T f v).symm.trans (hu.2 v).symm)))

end SpaceTimeOptimality.Optimality
