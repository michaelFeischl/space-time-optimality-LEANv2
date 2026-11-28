module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Hilbert-valued polynomial energy identity on a physical time slab,
the Radau companion paper. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Integrating a slab polynomial's derivative against the polynomial itself
gives half of the difference of endpoint energies. -/
theorem heatPolynomial_energy_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PolynomialModule ℝ H) (a b : ℝ) :
    (∫ t in a..b, inner ℝ
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))
      (PolynomialModule.eval t P)) =
      (‖PolynomialModule.eval b P‖ ^ 2 - ‖PolynomialModule.eval a P‖ ^ 2) / 2 := by
  let v := fun t : ℝ => PolynomialModule.eval t P
  let dv := fun t : ℝ => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)
  have h (t : ℝ) : HasDerivAt (fun s => ‖v s‖ ^ 2 / 2) (inner ℝ (dv t) (v t)) t := by
    have hd : HasDerivAt v (dv t) t := heatPolynomialModule_hasDerivAt_eval_internal P t
    convert hd.norm_sq.div_const 2 using 1
    rw [real_inner_comm]
    ring
  have continuous_eval (R : PolynomialModule ℝ H) :
      Continuous (fun t => PolynomialModule.eval t R) :=
    continuous_iff_continuousAt.mpr fun t =>
      (heatPolynomialModule_hasDerivAt_eval_internal R t).continuousAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun t _ => h t)
    (((continuous_eval (heatPolynomialModuleDerivativeInternal P)).inner
      (continuous_eval P)).intervalIntegrable a b)
  calc
    _ = ‖v b‖ ^ 2 / 2 - ‖v a‖ ^ 2 / 2 := hi
    _ = _ := by dsimp [v]; ring

/-- Common traces cancel the interior contributions when summing the physical
polynomial energy identities over a time partition. -/
theorem TimePartition.sum_slab_polynomial_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {tEnd : {t : ℝ // 0 < t}} (T : TimePartition tEnd)
    (q : Fin T.slabCount → PolynomialModule ℝ H) (w : Fin (T.slabCount + 1) → H)
    (hleft : ∀ i, PolynomialModule.eval (T.cut i.castSucc) (q i) = w i.castSucc)
    (hright : ∀ i, PolynomialModule.eval (T.cut i.succ) (q i) = w i.succ) :
    (∑ i, ∫ t in T.cut i.castSucc..T.cut i.succ, inner ℝ
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (q i)))
      (PolynomialModule.eval t (q i))) =
      (‖w (Fin.last T.slabCount)‖ ^ 2 - ‖w 0‖ ^ 2) / 2 := by
  simp_rw [heatPolynomial_energy_integral, hright, hleft]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  have hs := Fin.sum_univ_succ (fun j : Fin (T.slabCount + 1) => ‖w j‖ ^ 2)
  have hc := Fin.sum_univ_castSucc (fun j : Fin (T.slabCount + 1) => ‖w j‖ ^ 2)
  linarith

end SpaceTimeOptimality.Optimality
