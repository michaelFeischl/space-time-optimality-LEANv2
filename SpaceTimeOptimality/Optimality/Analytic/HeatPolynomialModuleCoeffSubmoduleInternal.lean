module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Coefficient recovery from submodule-valued evaluation on an interval. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- If a finite vector polynomial evaluates into a submodule throughout a
nonempty open interval, every coefficient belongs to that submodule. -/
theorem heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) (P : PolynomialModule ℝ E)
    (a b : ℝ) (hab : a < b)
    (h : ∀ t ∈ Ioo a b, PolynomialModule.eval t P ∈ S)
    (m : ℕ) : P.coeff m ∈ S := by
  let Q : PolynomialModule ℝ (E ⧸ S) := PolynomialModule.map ℝ S.mkQ P
  have hQ : Q = 0 := by
    apply heatPolynomialModule_eq_of_eqOn_Ioo_internal Q 0 a b hab
    intro t ht
    have heval : PolynomialModule.eval t Q =
        S.mkQ (PolynomialModule.eval t P) := by
      simpa [Q] using (PolynomialModule.eval_map ℝ S.mkQ P t)
    change PolynomialModule.eval t Q = PolynomialModule.eval t (0 : PolynomialModule ℝ (E ⧸ S))
    rw [heval]
    simpa using ((Submodule.Quotient.mk_eq_zero S).mpr (h t ht))
  have hc : Q.coeff m = 0 := by rw [hQ]; rfl
  have hmk : S.mkQ (P.coeff m) = 0 := by
    simpa [Q, PolynomialModule.map] using hc
  rw [S.mkQ_apply] at hmk
  exact (Submodule.Quotient.mk_eq_zero S).mp hmk

end SpaceTimeOptimality.Optimality
