module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeTestVectorLiteral
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeDualPairing
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimePivotLp
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! The actual distributional time derivative under the physical H pivot. -/

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The genuine distributional time-derivative relation on `(0,T)`: every
smooth scalar time test compactly supported in the open interval and every
spatial `v∈V` satisfy integration by parts under the Gelfand pivot. -/
def HasHeatWeakTimeDerivativeInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd)
    (du : HeatTimeL2VDual n Ω tEnd) : Prop :=
  ∀ φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤,
    ∀ v : SpatialH10 n Ω,
      heatTimeDualPairingInternal n Ω tEnd du
        (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) =
        - heatTimeDualPairingInternal n Ω tEnd (heatTimePivotLpInternal n Ω tEnd u)
          (heatTimeTestVectorInternal n Ω tEnd (deriv φ)
            (φ.contDiff.continuous_deriv (by simp))
            φ.hasCompactSupport.deriv v)

end SpaceTimeOptimality.Optimality
