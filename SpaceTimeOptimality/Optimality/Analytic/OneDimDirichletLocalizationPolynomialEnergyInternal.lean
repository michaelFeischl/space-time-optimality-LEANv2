module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationAffineInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialGraphEnergy

/-! The slab energy of the difference of two vector-valued polynomials,
including its actual pivot-valued time derivative. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem eval_cont (P : PolynomialModule ℝ V) : Continuous (fun t => PolynomialModule.eval t P) :=
  continuous_iff_continuousAt.mpr fun t => (heatPolynomialModule_hasDerivAt_eval_internal P t).continuousAt

private theorem integral_sub_le {E : Type*} [NormedAddCommGroup E] {a b : ℝ} (hab : a≤b)
    {f g : ℝ → E} (hf : Continuous f) (hg : Continuous g) :
    (∫ t in a..b,‖f t-g t‖^2) ≤ 2*((∫ t in a..b,‖f t‖^2)+(∫ t in a..b,‖g t‖^2)) := by
  have i1 : IntervalIntegrable (fun t => ‖f t‖^2) volume a b := (hf.norm.pow 2).intervalIntegrable a b
  have i2 : IntervalIntegrable (fun t => ‖g t‖^2) volume a b := (hg.norm.pow 2).intervalIntegrable a b
  have h (t : ℝ) : ‖f t-g t‖^2≤2*(‖f t‖^2+‖g t‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖f t‖-‖g t‖)])
  rw [← intervalIntegral.integral_add i1 i2,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((hf.sub hg).norm.pow 2 |>.intervalIntegrable a b)
    (((hf.norm.pow 2).add (hg.norm.pow 2)).const_mul 2 |>.intervalIntegrable a b)
  exact fun t _ => h t

/-- Any polynomial with the pointwise difference of two polynomial
values has at most twice the sum of their slab graph energies. -/
theorem oneDimDirichletPolynomialEnergy_sub_le_internal (a b : ℝ) (hab : a<b) (J : V →L[ℝ] Y)
    (A B R : PolynomialModule ℝ V)
    (hs : ∀ t,PolynomialModule.eval t R=PolynomialModule.eval t A-PolynomialModule.eval t B) :
    oneDimDirichletPolynomialEnergyInternal a b J R ≤
      2*(oneDimDirichletPolynomialEnergyInternal a b J A+oneDimDirichletPolynomialEnergyInternal a b J B) := by
  have hd (t) : J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal R)) =
      J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal A))-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)) := by
    rw [← map_sub]
    apply congrArg J
    apply (heatPolynomialModule_hasDerivAt_eval_internal R t).unique
    rw [funext hs]
    exact (heatPolynomialModule_hasDerivAt_eval_internal A t).sub (heatPolynomialModule_hasDerivAt_eval_internal B t)
  have hv := integral_sub_le hab.le (eval_cont A) (eval_cont B)
  have ht := integral_sub_le hab.le (J.continuous.comp (eval_cont (heatPolynomialModuleDerivativeInternal A)))
    (J.continuous.comp (eval_cont (heatPolynomialModuleDerivativeInternal B)))
  unfold oneDimDirichletPolynomialEnergyInternal
  simp_rw [hs,hd]
  exact (add_le_add hv ht).trans_eq (by dsimp only [Function.comp_apply]; ring)

/-- Canonical physical half-open-slab polynomial class measured with its
actual interval integral. -/
theorem oneDimDirichletPolynomial_evalLp_sq_internal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (hab : a<b) (P : PolynomialModule ℝ E) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab P‖^2=∫ t in a..b,‖PolynomialModule.eval t P‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : E => ‖z‖^2) ht

theorem oneDimDirichletPolynomial_compLp_sq_internal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (hab : a<b) (J : V →L[ℝ] E) (P : PolynomialModule ℝ V) :
    ‖J.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P)‖^2=∫ t in a..b,‖J (PolynomialModule.eval t P)‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [J.coeFn_compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P),
    (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp] with t h ht
  rw [real_inner_self_eq_norm_sq,h]
  exact congrArg (fun z : V => ‖J z‖^2) ht

end SpaceTimeOptimality.Optimality
