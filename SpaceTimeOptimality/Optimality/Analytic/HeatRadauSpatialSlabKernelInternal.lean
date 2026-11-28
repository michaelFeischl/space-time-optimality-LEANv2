module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauZeroStageDissipationInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientInjectiveOfBounded
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInjectiveInternal

/-! The homogeneous nodal equations force a zero-incoming spatial Sobolev
polynomial to vanish throughout a physical time slab. -/

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem derivative_map_eval {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : V →L[ℝ] H)
    (P : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (PolynomialModule.map ℝ L.toLinearMap P)) =
      L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal _ t).unique
  have h (x : ℝ) : PolynomialModule.eval x (PolynomialModule.map ℝ L.toLinearMap P) =
      L (PolynomialModule.eval x P) := PolynomialModule.eval_map ℝ L.toLinearMap P x
  rw [funext h]
  exact L.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal P t)

/-- Each nodal stiffness term vanishes by the Radau energy identity.
Gradient injectivity and the incoming value then determine a zero slab polynomial. -/
theorem HeatRightRadauRuleInternal.spatialPolynomial_eq_zero_of_homogeneous_stages
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [hΩ : Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {k : ℕ} {hk : 2 ≤ k} {a b : ℝ} {hab : a < b}
    (R : HeatRightRadauRuleInternal k hk a b hab) (P : PolynomialModule ℝ (SpatialH10 n Ω))
    (hdeg : ∀ m, k < m → P.coeff m = 0) (hleft : PolynomialModule.eval a P = 0)
    (hstage : ∀ i,
      inner ℝ (PolynomialModule.eval (R.node i) (heatPolynomialModuleDerivativeInternal P)).value.val
        (PolynomialModule.eval (R.node i) P).value.val +
      ‖SpatialH10.gradient n Ω (PolynomialModule.eval (R.node i) P)‖ ^ 2 = 0) : P = 0 := by
  let L := spatialH10ValueContinuousInternal n Ω
  let q := PolynomialModule.map ℝ L.toLinearMap P
  have heval (t : ℝ) : PolynomialModule.eval t q = L (PolynomialModule.eval t P) :=
    PolynomialModule.eval_map ℝ L.toLinearMap P t
  have hd (t : ℝ) : PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal q) =
      L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) :=
    derivative_map_eval L P t
  have hqdeg (m : ℕ) (hm : k < m) : q.coeff m = 0 := by
    change L (P.coeff m) = 0
    rw [hdeg m hm, map_zero]
  have hqleft : PolynomialModule.eval a q = 0 := by rw [heval, hleft, map_zero]
  let c (i : Fin k) := ‖SpatialH10.gradient n Ω (PolynomialModule.eval (R.node i) P)‖ ^ 2
  have hc (i : Fin k) : c i = 0 := by
    apply R.dissipation_eq_zero_of_zero_incoming q hqdeg hqleft c (fun l => sq_nonneg _) _ i
    intro l
    rw [hd, heval]
    simpa only [L, c, spatialH10ValueContinuousInternal_apply] using hstage l
  have hzero (i : Fin k) : PolynomialModule.eval (R.node i) P = 0 := by
    apply spatialH10GradientLinear_injective_of_bounded n Ω hΩ.out
    rw [map_zero, spatialH10GradientLinear_apply]
    exact norm_eq_zero.mp ((sq_eq_zero_iff).mp (hc i))
  have ha : a ∉ Set.range R.node := by
    rintro ⟨i, hi⟩
    have hfirst : a < R.node i := R.first_gt_left.trans_le (R.strictMono_node.monotone
      (show (⟨0, by omega⟩ : Fin k) ≤ i from Nat.zero_le i.val))
    exact hfirst.ne hi.symm
  apply heatPolynomialModule_eq_of_fin_nodes_internal (Fin.cons a R.node)
    (Fin.cons_injective_of_injective ha R.strictMono_node.injective)
  · exact fun m hm => hdeg m (by omega)
  · simp
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero, map_zero] using hleft
    | succ i => simpa only [Fin.cons_succ, map_zero] using hzero i

end SpaceTimeOptimality.Optimality
