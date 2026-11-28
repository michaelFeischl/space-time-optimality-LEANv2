module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSnocOrderInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInterpolationInternal

/-!
Scalar polynomial interpolation at the selected unit right-Radau nodes.
This is the representation bridge for the cited scalar identity of
Andreev--Schweitzer, Lemma 3.1; no energy identity is asserted here.
-/

@[expose] public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

noncomputable def heatRightRadauScalarUnitNodes_internal (j : ℕ) :
    Fin (j + 2) → ℝ :=
  Fin.snoc (heatRightRadauUnitRule_internal j).1 1

theorem heatRightRadauScalarUnitNodes_injective_internal (j : ℕ) :
    Function.Injective (heatRightRadauScalarUnitNodes_internal j) := by
  have h := (heatRightRadau_unit_rule_iff j
    (heatRightRadauUnitRule_internal j)).mp rfl
  rcases h with ⟨hmono, hroots, _⟩
  exact (heatRightRadau_snoc_strictMono_internal
    (heatRightRadauUnitRule_internal j).1 1 hmono
    (fun i => (hroots i).2.1)).injective

/-- The scalar degree-`≤j+1` polynomial interpolating a scalar polynomial
at all `j+2` selected unit right-Radau nodes. -/
noncomputable def heatRightRadauScalarInterpolation_internal
    (j : ℕ) (p : ℝ[X]) :
    {q : PolynomialModule ℝ ℝ //
      ∀ m : ℕ, j + 2 ≤ m → q.coeff m = 0} :=
  Classical.choose (heatPolynomialModule_fin_nodes_existsUnique_internal
    (heatRightRadauScalarUnitNodes_internal j)
    (heatRightRadauScalarUnitNodes_injective_internal j)
    (fun i => p.eval (heatRightRadauScalarUnitNodes_internal j i)))

/-- The selected scalar interpolant matches the input at every selected
right-Radau node. -/
theorem heatRightRadauScalarInterpolation_nodes_internal
    (j : ℕ) (p : ℝ[X]) (i : Fin (j + 2)) :
    PolynomialModule.eval (heatRightRadauScalarUnitNodes_internal j i)
      (heatRightRadauScalarInterpolation_internal j p).val =
        p.eval (heatRightRadauScalarUnitNodes_internal j i) := by
  exact (Classical.choose_spec
    (heatPolynomialModule_fin_nodes_existsUnique_internal
      (heatRightRadauScalarUnitNodes_internal j)
      (heatRightRadauScalarUnitNodes_injective_internal j)
      (fun i => p.eval (heatRightRadauScalarUnitNodes_internal j i)))).1 i

/-- All-node characterization: any degree-`≤j+1` scalar polynomial
with the input's selected nodal values is the concrete interpolant. -/
theorem heatRightRadauScalarInterpolation_eq_iff_internal
    (j : ℕ) (p : ℝ[X])
    (q : {q : PolynomialModule ℝ ℝ //
      ∀ m : ℕ, j + 2 ≤ m → q.coeff m = 0}) :
    q = heatRightRadauScalarInterpolation_internal j p ↔
      ∀ i : Fin (j + 2),
        PolynomialModule.eval (heatRightRadauScalarUnitNodes_internal j i) q.val =
          p.eval (heatRightRadauScalarUnitNodes_internal j i) := by
  constructor
  · intro h i
    rw [h]
    exact heatRightRadauScalarInterpolation_nodes_internal j p i
  · intro h
    exact (Classical.choose_spec
      (heatPolynomialModule_fin_nodes_existsUnique_internal
        (heatRightRadauScalarUnitNodes_internal j)
        (heatRightRadauScalarUnitNodes_injective_internal j)
        (fun i => p.eval (heatRightRadauScalarUnitNodes_internal j i)))).2 q h

/-- The selected interpolant is exactly the unique generic finite-node
interpolant after specializing that theorem to scalar polynomial values. -/
theorem heatRightRadauScalarInterpolation_generic_unique_internal
    (j : ℕ) (p : ℝ[X]) :
    ∃! q : {q : PolynomialModule ℝ ℝ //
      ∀ m : ℕ, j + 2 ≤ m → q.coeff m = 0},
      ∀ i : Fin (j + 2),
        PolynomialModule.eval (heatRightRadauScalarUnitNodes_internal j i) q.val =
          p.eval (heatRightRadauScalarUnitNodes_internal j i) :=
  heatPolynomialModule_fin_nodes_existsUnique_internal
    (heatRightRadauScalarUnitNodes_internal j)
    (heatRightRadauScalarUnitNodes_injective_internal j)
    (fun i => p.eval (heatRightRadauScalarUnitNodes_internal j i))

/-- The selected scalar interpolant, viewed as an ordinary real
polynomial, has degree below the number of selected nodes. -/
theorem heatRightRadauScalarInterpolation_poly_degree_lt_internal
    (j : ℕ) (p : ℝ[X]) :
    (PolynomialModule.equivPolynomial
      (heatRightRadauScalarInterpolation_internal j p).val).degree < j + 2 := by
  apply (Polynomial.degree_lt_iff_coeff_zero _ (j + 2)).mpr
  intro m hm
  change (heatRightRadauScalarInterpolation_internal j p).val.coeff m = 0
  exact (heatRightRadauScalarInterpolation_internal j p).property m hm

/-- The ordinary scalar polynomial representation matches the source
polynomial input at every selected right-Radau node. -/
theorem heatRightRadauScalarInterpolation_poly_nodes_internal
    (j : ℕ) (p : ℝ[X]) (i : Fin (j + 2)) :
    (PolynomialModule.equivPolynomial
      (heatRightRadauScalarInterpolation_internal j p).val).eval
        (heatRightRadauScalarUnitNodes_internal j i) =
      p.eval (heatRightRadauScalarUnitNodes_internal j i) := by
  have heval (q : PolynomialModule ℝ ℝ) (t : ℝ) :
      (PolynomialModule.equivPolynomial q).eval t =
        PolynomialModule.eval t q := by
    simp only [Polynomial.eval_eq_sum, PolynomialModule.eval]
    change q.coeff.sum (fun e a => a * t ^ e) =
      q.coeff.sum (fun e a => t ^ e • a)
    simp [smul_eq_mul, mul_comm]
  rw [heval]
  exact heatRightRadauScalarInterpolation_nodes_internal j p i

end SpaceTimeOptimality.Optimality
