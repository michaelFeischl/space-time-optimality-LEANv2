module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInjectiveInternal
public import Mathlib.LinearAlgebra.Lagrange

/-! Finite-node Lagrange interpolation for real-vector-valued polynomials. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Every set of values at distinct real nodes has a unique vector-valued
polynomial interpolant with coefficient support below the node count. -/
theorem heatPolynomialModule_fin_nodes_existsUnique_internal
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r)
    (v : Fin k → Z) :
    ∃! p : {p : PolynomialModule ℝ Z //
        ∀ m : ℕ, k ≤ m → p.coeff m = 0},
      ∀ i : Fin k, PolynomialModule.eval (r i) p.val = v i := by
  classical
  let p : PolynomialModule ℝ Z :=
    ∑ i : Fin k, (Lagrange.basis Finset.univ r i) •
      PolynomialModule.single ℝ 0 (v i)
  have hp : ∀ m : ℕ, k ≤ m → p.coeff m = 0 := by
    intro m hm
    simp only [p, PolynomialModule.coeff_sum, Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro i hi
    rw [PolynomialModule.smul_single_apply]
    simp only [Nat.zero_le, ite_true, Nat.sub_zero]
    have hdegree : (Lagrange.basis Finset.univ r i).degree < k := by
      rw [Lagrange.degree_basis (fun _ _ _ _ hij => hr hij) (Finset.mem_univ i)]
      simp only [Finset.card_fin]
      exact_mod_cast Nat.pred_lt (by have := i.isLt; omega : k ≠ 0)
    rw [(Polynomial.degree_lt_iff_coeff_zero _ k).mp hdegree m hm, zero_smul]
  have heval : ∀ i : Fin k, PolynomialModule.eval (r i) p = v i := by
    intro i
    simp only [p, map_sum, PolynomialModule.eval_smul, PolynomialModule.eval_single,
      pow_zero, one_smul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Lagrange.eval_basis_self (fun _ _ _ _ hij => hr hij) (Finset.mem_univ i),
      one_smul]
    have hzero :
        ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i,
          (Lagrange.basis Finset.univ r j).eval (r i) • v j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [Lagrange.eval_basis_of_ne (Finset.ne_of_mem_erase hj) (Finset.mem_univ i), zero_smul]
    simp only [hzero, add_zero]
  refine ⟨⟨p, hp⟩, heval, ?_⟩
  intro q hq
  apply Subtype.ext
  exact heatPolynomialModule_eq_of_fin_nodes_internal r hr q.val p
    q.property hp (fun i => (hq i).trans (heval i).symm)

end SpaceTimeOptimality.Optimality
