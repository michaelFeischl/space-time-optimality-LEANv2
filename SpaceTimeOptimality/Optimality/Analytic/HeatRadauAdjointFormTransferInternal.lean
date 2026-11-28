module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalInjectiveInternal

/-! Transfer of the time derivative, elliptic term, and genuine dual
forcing to the same alternate test on a physical slab. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Both physical terms of the discrete heat residual are preserved by
moving the Radau interpolation to the alternate test. -/
theorem TimePartition.radauAdjointLocal_heatResidual_eq_internal
    (J : V →L[ℝ] H) (D U ψ : PolynomialModule ℝ V)
    (hD : ∀ m, j+1<m → D.coeff m=0) (hU : ∀ m, j+2<m → U.coeff m=0) (hψ : ∀ m, j+1<m → ψ.coeff m=0) :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let RU := (P.radauInterpolantPolynomialInternal i j U).val
    let v := P.radauAdjointLocalInternal i j ψ
    (∫ t in a..b, inner ℝ (J (PolynomialModule.eval t D)) (J (PolynomialModule.eval t ψ))) +
      (∫ t in a..b, inner ℝ (PolynomialModule.eval t RU) (PolynomialModule.eval t ψ)) =
    (∫ t in a..b, inner ℝ (J (PolynomialModule.eval t D)) (J (v t))) +
      (∫ t in a..b, inner ℝ (PolynomialModule.eval t U) (v t)) := by
  let I := ContinuousLinearMap.id ℝ V
  have hd := P.radauAdjointLocal_integral_internal i j J J D ψ (fun t ht => hD t (by omega)) hψ
  dsimp only at hd
  rw [P.radauInterpolantPolynomial_fixed_low_internal i j D hD] at hd
  exact congrArg₂ (·+·) hd (P.radauAdjointLocal_integral_internal i j I I U ψ hU hψ)

/-- The source identity with the discrete form is equivalent to the ordinary
physical heat-form identity on the alternate test. Only the coefficient
degrees enter the transfer. The forcing takes values in the full dual. -/
theorem TimePartition.radauAdjointLocal_heatForm_iff_internal
    (J : V →L[ℝ] H) (D U ψ : PolynomialModule ℝ V) (S : PolynomialModule ℝ (StrongDual ℝ V))
    (hD : ∀ m, j+1<m → D.coeff m=0) (hU : ∀ m, j+2<m → U.coeff m=0)
    (hS : ∀ m, j+2<m → S.coeff m=0) (hψ : ∀ m, j+1<m → ψ.coeff m=0) :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let RU := (P.radauInterpolantPolynomialInternal i j U).val
    let RS := (P.radauInterpolantPolynomialInternal i j S).val
    let v := P.radauAdjointLocalInternal i j ψ
    ((∫ t in a..b, inner ℝ (J (PolynomialModule.eval t D)) (J (PolynomialModule.eval t ψ))) +
      (∫ t in a..b, inner ℝ (PolynomialModule.eval t RU) (PolynomialModule.eval t ψ)) =
      ∫ t in a..b, (PolynomialModule.eval t RS) (PolynomialModule.eval t ψ)) ↔
    ((∫ t in a..b, inner ℝ (J (PolynomialModule.eval t D)) (J (v t))) +
      (∫ t in a..b, inner ℝ (PolynomialModule.eval t U) (v t)) =
      ∫ t in a..b, (PolynomialModule.eval t S) (v t)) := by
  intro a b RU RS v
  let R : StrongDual ℝ V →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let I := ContinuousLinearMap.id ℝ V
  have hs := P.radauAdjointLocal_integral_internal i j R I S ψ hS hψ
  have pair (d : StrongDual ℝ V) (z : V) : inner ℝ (R d) (I z) = d z := InnerProductSpace.toDual_symm_apply
  simp only [pair] at hs
  rw [P.radauAdjointLocal_heatResidual_eq_internal i j J D U ψ hD hU hψ,hs]

end SpaceTimeOptimality.Optimality
