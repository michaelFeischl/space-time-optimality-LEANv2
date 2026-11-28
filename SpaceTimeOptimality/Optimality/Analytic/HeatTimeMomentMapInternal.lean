module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Time moments commute with bounded linear maps on the physical Hilbert fibers. -/
public section
open Set MeasureTheory
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

theorem heatTimeMomentOn_mapCLM_internal
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {a b : ℝ} {hab : a < b} {k : ℕ}
    {u : Lp E 2 (volume.restrict (Ioc a b))} {P : PolynomialModule ℝ E}
    (hP : IsHeatTimeMomentOnInternal a b hab k u P) (L : E →L[ℝ] F) :
    IsHeatTimeMomentOnInternal a b hab k (L.compLp u)
      (PolynomialModule.map ℝ L.toLinearMap P) := by

  constructor
  · intro m hm
    change L (P.coeff m) = 0
    rw [hP.1 m hm, map_zero]
  · intro Q hQ
    let R := PolynomialModule.map ℝ L.adjoint.toLinearMap Q
    have hR (m : ℕ) (hm : k < m) : R.coeff m = 0 := by
      change L.adjoint (Q.coeff m) = 0
      rw [hQ m hm, map_zero]
    have ho := hP.2 R hR
    rw [L2.inner_def] at ho ⊢
    refine Eq.trans ?_ ho
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (L.compLp u)
        (heatPolynomialModule_evalLp_Ioc_internal a b hab (PolynomialModule.map ℝ L.toLinearMap P)),
      L.coeFn_compLp u,
      (heatPolynomialModule_eval_memLp_Ioc_internal (PolynomialModule.map ℝ L.toLinearMap P) a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab).coeFn_toLp,
      Lp.coeFn_sub u (heatPolynomialModule_evalLp_Ioc_internal a b hab P),
      (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal R a b hab).coeFn_toLp]
      with t hs hl hp hq hs' hp' hr
    change (heatPolynomialModule_evalLp_Ioc_internal a b hab
      (PolynomialModule.map ℝ L.toLinearMap P)) t =
      PolynomialModule.eval t (PolynomialModule.map ℝ L.toLinearMap P) at hp
    change (heatPolynomialModule_evalLp_Ioc_internal a b hab Q) t = PolynomialModule.eval t Q at hq
    change (heatPolynomialModule_evalLp_Ioc_internal a b hab P) t = PolynomialModule.eval t P at hp'
    change (heatPolynomialModule_evalLp_Ioc_internal a b hab R) t = PolynomialModule.eval t R at hr
    simp only [Pi.sub_apply] at hs hs'
    rw [hs, hl, hp, hq, hs', hp', hr]
    rw [show PolynomialModule.eval t (PolynomialModule.map ℝ L.toLinearMap P) =
      L (PolynomialModule.eval t P) from PolynomialModule.eval_map ℝ L.toLinearMap P t,
      ← map_sub]
    change ⟪L (u t-PolynomialModule.eval t P), PolynomialModule.eval t Q⟫_ℝ =
      ⟪u t-PolynomialModule.eval t P, PolynomialModule.eval t R⟫_ℝ
    rw [show PolynomialModule.eval t R = L.adjoint (PolynomialModule.eval t Q) from
      PolynomialModule.eval_map ℝ L.adjoint.toLinearMap Q t]
    exact (L.adjoint_inner_right _ _).symm

end SpaceTimeOptimality.Optimality
