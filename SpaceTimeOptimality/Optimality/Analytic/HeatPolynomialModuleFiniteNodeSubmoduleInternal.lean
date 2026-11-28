module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInjectiveInternal
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Recover submodule membership of polynomial coefficients from finite-node values. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A vector polynomial of degree below the number of distinct nodes has all
coefficients in a submodule if all of its node values lie in that submodule. -/
theorem heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) {n : ℕ}
    (r : Fin n → ℝ) (q : PolynomialModule ℝ E)
    (hr : Function.Injective r)
    (hdegree : ∀ m : ℕ, n ≤ m → q.coeff m = 0)
    (hnodes : ∀ i : Fin n, PolynomialModule.eval (r i) q ∈ S) :
    ∀ m : ℕ, q.coeff m ∈ S := by
  let Q : PolynomialModule ℝ (E ⧸ S) := PolynomialModule.map ℝ S.mkQ q
  have hdegreeQ : ∀ m : ℕ, n ≤ m → Q.coeff m = 0 := by
    intro m hm
    change S.mkQ (q.coeff m) = 0
    rw [hdegree m hm, map_zero]
  have hdegree0 : ∀ m : ℕ, n ≤ m →
      (0 : PolynomialModule ℝ (E ⧸ S)).coeff m = 0 := by
    intro m _
    rfl
  have hnodesQ : ∀ i : Fin n,
      PolynomialModule.eval (r i) Q =
        PolynomialModule.eval (r i) (0 : PolynomialModule ℝ (E ⧸ S)) := by
    intro i
    have heval : PolynomialModule.eval (r i) Q =
        S.mkQ (PolynomialModule.eval (r i) q) := by
      simpa [Q] using (PolynomialModule.eval_map ℝ S.mkQ q (r i))
    rw [heval]
    simpa using ((Submodule.Quotient.mk_eq_zero S).mpr (hnodes i))
  have hQ : Q = 0 :=
    heatPolynomialModule_eq_of_fin_nodes_internal r hr Q 0
      hdegreeQ hdegree0 hnodesQ
  intro m
  have hc : Q.coeff m = 0 := by rw [hQ]; rfl
  have hmk : S.mkQ (q.coeff m) = 0 := by
    simpa [Q, PolynomialModule.map] using hc
  rw [S.mkQ_apply] at hmk
  exact (Submodule.Quotient.mk_eq_zero S).mp hmk

end SpaceTimeOptimality.Optimality
