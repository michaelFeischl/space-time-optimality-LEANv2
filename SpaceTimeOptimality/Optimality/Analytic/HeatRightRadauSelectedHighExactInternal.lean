module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrthogonalSpanInternal
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! High-degree exactness of the selected unit right-Radau quadrature. -/

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The actual chosen right-Radau rule is exact through degree `2k-2`, where
`k=j+2`, without any external quadrature assumption. -/
theorem heatRightRadau_selected_unit_high_exact_internal (j : ℕ)
    (q : ℝ[X]) (hq : q.natDegree ≤ 2 * (j + 2) - 2) :
    (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
      ∑ i : Fin (j + 2), (heatRightRadauUnitRule_internal j).2 i *
        q.eval ((Fin.snoc (heatRightRadauUnitRule_internal j).1 1 :
          Fin (j + 2) → ℝ) i) := by
  classical
  let p : ℝ[X] := heatRightRadauOrthogonalPolynomial_internal j
  let F : ℝ[X] := (X - C 1) * p
  let R : ℝ[X] := q %ₘ F
  let D : ℝ[X] := q /ₘ F
  let U := heatRightRadauUnitRule_internal j
  let r : Fin (j + 2) → ℝ := Fin.snoc U.1 1
  have hpMonic : p.Monic := heatRightRadauOrthogonalPolynomial_monic_internal j
  have hFMonic : F.Monic := (monic_X_sub_C 1).mul hpMonic
  have hFdegree : F.natDegree = j + 2 := by
    rw [show F = (X - C 1) * p from rfl, (monic_X_sub_C 1).natDegree_mul hpMonic,
      natDegree_X_sub_C]
    have hpDegree : p.natDegree = j + 1 :=
      heatRightRadauOrthogonalPolynomial_degree_internal j
    omega
  have hFneOne : F ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [hFdegree] at this
    simp at this
  have hDdegree : D.natDegree ≤ j := by
    rw [show D = q /ₘ F from rfl, natDegree_divByMonic q hFMonic, hFdegree]
    omega
  have hRdegree : R.degree < ((j + 2 : ℕ) : WithBot ℕ) := by
    by_cases hRzero : R = 0
    · rw [hRzero, degree_zero]
      exact WithBot.bot_lt_coe (j + 2)
    · apply (natDegree_lt_iff_degree_lt hRzero).mp
      rw [show R = q %ₘ F from rfl]
      exact (natDegree_modByMonic_lt q hFMonic hFneOne).trans_eq hFdegree
  have hLow := (heatRightRadau_unit_rule_iff j U).mp rfl
  have hRexact := hLow.2.2 R hRdegree
  have hDorth := heatRightRadauOrthogonalPolynomial_test_internal j D hDdegree
  have hDivIntegral :
      (∫ t : ℝ, (F * D).eval t ∂(volume.restrict (Ioo 0 1))) = 0 := by
    have heval (t : ℝ) : (F * D).eval t = -((1 - t) * p.eval t * D.eval t) := by
      simp only [F, eval_mul, eval_sub, eval_X, eval_C]
      ring
    have hfun : (fun t : ℝ => (F * D).eval t) =
        (fun t : ℝ => -((1 - t) * p.eval t * D.eval t)) := funext heval
    rw [hfun, integral_neg]
    change (∫ t : ℝ, (1 - t) * p.eval t * D.eval t
      ∂(volume.restrict (Ioo 0 1))) = 0 at hDorth
    rw [hDorth]
    exact neg_zero
  have hdecomp : R + F * D = q := modByMonic_add_div q F
  have hIntegrable (s : ℝ[X]) :
      Integrable (fun t : ℝ => s.eval t) (volume.restrict (Ioo 0 1)) := by
    have hc : Continuous (fun t : ℝ => s.eval t) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hNodeZero (i : Fin (j + 2)) : F.eval (r i) = 0 := by
    cases i using Fin.lastCases with
    | last => simp [F, r]
    | cast i =>
        have hroot := hLow.2.1 i
        have hpRoot : p.eval (U.1 i) = 0 := hroot.2.2
        simp only [F, r, Fin.snoc_castSucc, eval_mul, eval_sub, eval_X, eval_C,
          hpRoot, mul_zero]
  calc
    (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        (∫ t : ℝ, R.eval t + (F * D).eval t ∂(volume.restrict (Ioo 0 1))) := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun t => by
            change q.eval t = R.eval t + (F * D).eval t
            calc
              q.eval t = (R + F * D).eval t := congrArg (eval t) hdecomp.symm
              _ = _ := eval_add)
    _ = (∫ t : ℝ, R.eval t ∂(volume.restrict (Ioo 0 1))) +
        (∫ t : ℝ, (F * D).eval t ∂(volume.restrict (Ioo 0 1))) := by
          exact integral_add (hIntegrable R) (hIntegrable (F * D))
    _ = ∑ i : Fin (j + 2), U.2 i * q.eval (r i) := by
          rw [hDivIntegral, add_zero, hRexact]
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          rw [← hdecomp, eval_add, eval_mul, hNodeZero i, zero_mul, add_zero]
    _ = _ := rfl

end SpaceTimeOptimality.Optimality
