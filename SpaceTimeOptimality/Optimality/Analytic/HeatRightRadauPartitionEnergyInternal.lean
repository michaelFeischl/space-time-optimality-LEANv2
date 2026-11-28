module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialRadauEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolationCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalLpInternal
import Mathlib.Tactic.Linarith

/-! The piecewise right-Radau energy inequality on the installed half-open
slabs, from the physical scalar quadrature rule in the Radau companion paper. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- For continuous piecewise degree-k data, pairing the slab derivative
with the chosen right-Radau interpolant controls the endpoint energy change.
The quadrature rule must have exactly the selected nodes on each physical slab. -/
theorem TimePartition.rightRadauInterpolation_partition_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {tEnd : {t : ℝ // 0 < t}} (T : TimePartition tEnd) (j : ℕ)
    (rules : ∀ i : Fin T.slabCount, HeatRightRadauRuleInternal (j + 2) (by omega)
      (T.cut i.castSucc) (T.cut i.succ) (T.cut_strictMono i.castSucc_lt_succ))
    (hnodes : ∀ i, (rules i).node = T.rightRadauNode i j)
    (q : Fin T.slabCount → PolynomialModule ℝ H)
    (hq : ∀ i m, j + 2 < m → (q i).coeff m = 0) (w : Fin (T.slabCount + 1) → H)
    (hleft : ∀ i, PolynomialModule.eval (T.cut i.castSucc) (q i) = w i.castSucc)
    (hright : ∀ i, PolynomialModule.eval (T.cut i.succ) (q i) = w i.succ) :
    let f (i : Fin T.slabCount) : ContinuousMap (T.slab i) H :=
      ⟨fun t => PolynomialModule.eval t.val (q i),
        (heatTemporalPolynomial_eval_continuous_internal _).comp continuous_subtype_val⟩
    ∃ s : Fin T.slabCount → PolynomialModule ℝ H,
      (∀ i (t : T.slab i), (T.rightRadauInterpolation i j H (f i)).val t =
        PolynomialModule.eval t.val (s i)) ∧
      (‖w (Fin.last T.slabCount)‖ ^ 2 - ‖w 0‖ ^ 2) / 2 ≤
        ∑ i, ∫ t in T.cut i.castSucc..T.cut i.succ, inner ℝ
          (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (q i)))
          (PolynomialModule.eval t (s i)) := by
  classical
  intro f
  let F i := T.rightRadauInterpolation i j H (f i)
  choose S hS using fun i => (F i).property
  refine ⟨fun i => (S i).val, hS, ?_⟩
  rw [← T.sum_slab_polynomial_energy q w hleft hright]
  apply Finset.sum_le_sum
  intro i _
  have hstage (l : Fin (j + 2)) :
      PolynomialModule.eval ((rules i).node l) (q i) =
        PolynomialModule.eval ((rules i).node l) (S i).val := by
    rw [hnodes i]
    let t : T.slab i := ⟨T.rightRadauNode i j l, T.rightRadauNode_mem_slab i j l⟩
    have h := (T.rightRadauInterpolation_iff i j H (f i) (F i)).mp rfl l
    exact h.symm.trans (hS i t)
  rw [heatPolynomial_energy_integral,
    (rules i).integral_derivative_inner_interpolant (q i) (S i).val (hq i)
      (fun m hm => (S i).property m (by omega)) hstage]
  linarith [sq_nonneg (‖PolynomialModule.eval (T.cut i.castSucc) (q i) -
    PolynomialModule.eval (T.cut i.castSucc) (S i).val‖)]

end SpaceTimeOptimality.Optimality
