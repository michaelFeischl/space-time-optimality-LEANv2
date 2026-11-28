module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeDerivativeRelation

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeTestVectorLiteral

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeDualPairingIntegral
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimePivotLp
public import SpaceTimeOptimality.Optimality.Analytic.SpatialPivotL2Density
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The embedded test has the expected pointwise scalar product almost
everywhere on the source time interval. -/
theorem heatTimeTestVectorInternal_ae
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (v : SpatialH10 n Ω) :
    (show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) from
      heatTimeTestVectorInternal n Ω tEnd f hf hc v) =ᵐ[
        volume.restrict (Set.Ioo 0 tEnd.val)]
      (fun t : ℝ => f t • v) := by
  unfold heatTimeTestVectorInternal
  exact MemLp.coeFn_toLp _

/-- The full-carrier time pivot is exactly the composition of the canonical
continuous `Lp` maps induced by `V → H` and `H → V*`. -/
theorem heatTimePivotLpInternal_eq_compLpL
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) :
    heatTimePivotLpInternal n Ω tEnd u =
      ((spatialGelfandPivotCLMInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))).comp
        ((spatialH10ValueContinuousInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))) u := by
  rfl

/-- The relation's two class-safe pairings are exactly the corresponding
restricted Lebesgue integrals of pointwise `V*` evaluation. -/
theorem hasHeatWeakTimeDerivativeInternal_iff_integrals
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (du : HeatTimeL2VDual n Ω tEnd) :
    HasHeatWeakTimeDerivativeInternal n Ω tEnd u du ↔
      ∀ φ : TestFunction
          (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
        ∀ v : SpatialH10 n Ω,
          (∫ t : ℝ,
              heatTimeDualPairingIntegrandInternal n Ω tEnd du
                (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) t
              ∂(volume.restrict (Set.Ioo 0 tEnd.val))) =
            - (∫ t : ℝ,
                heatTimeDualPairingIntegrandInternal n Ω tEnd
                  (heatTimePivotLpInternal n Ω tEnd u)
                  (heatTimeTestVectorInternal n Ω tEnd (deriv φ)
                    (φ.contDiff.continuous_deriv (by simp))
                    φ.hasCompactSupport.deriv v) t
                ∂(volume.restrict (Set.Ioo 0 tEnd.val))) := by
  simp only [HasHeatWeakTimeDerivativeInternal,
    heatTimeDualPairingInternal_eq_integral]

/-- Two weak time-derivative candidates agree against every supported smooth
scalar time test and every spatial test value. -/
theorem hasHeatWeakTimeDerivativeInternal_pairing_eq
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (du₁ du₂ : HeatTimeL2VDual n Ω tEnd)
    (h₁ : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du₁)
    (h₂ : HasHeatWeakTimeDerivativeInternal n Ω tEnd u du₂)
    (φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤)
    (v : SpatialH10 n Ω) :
    heatTimeDualPairingInternal n Ω tEnd du₁
      (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) =
    heatTimeDualPairingInternal n Ω tEnd du₂
      (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) := by
  exact (h₁ φ v).trans (h₂ φ v).symm

end SpaceTimeOptimality.Optimality
