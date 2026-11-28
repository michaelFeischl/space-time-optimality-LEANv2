module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationEndpointInternal

/-! The actual affine endpoint correction and its local graph energy. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The unique affine time polynomial with prescribed two endpoint
corrections on a positive physical interval. -/
noncomputable def oneDimDirichletAffineCorrectionInternal (a b : ℝ) (l r : V) : PolynomialModule ℝ V :=
  let d := (b-a)⁻¹ • (r-l)
  PolynomialModule.single ℝ 0 (l-a • d)+PolynomialModule.single ℝ 1 d

theorem oneDimDirichletAffineCorrection_spec_internal (a b : ℝ) (hab : a<b) (l r : V) :
    let W := oneDimDirichletAffineCorrectionInternal a b l r
    (∀ n,1<n → W.coeff n=0) ∧ PolynomialModule.eval a W=l ∧ PolynomialModule.eval b W=r ∧
    (∀ t,PolynomialModule.eval t W=(1-(t-a)/(b-a)) • l+((t-a)/(b-a)) • r) ∧
    ∀ t,PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W)=(b-a)⁻¹ • (r-l) := by
  intro W
  let d := (b-a)⁻¹ • (r-l)
  have hval (t) : PolynomialModule.eval t W=(l-a • d)+t • d := by
    simp only [W,oneDimDirichletAffineCorrectionInternal,map_add,PolynomialModule.eval_single,pow_zero,one_smul,pow_one,d]
  have hshape (t) : PolynomialModule.eval t W=(1-(t-a)/(b-a)) • l+((t-a)/(b-a)) • r := by
    rw [hval,show (l-a • d)+t • d=l+(t-a) • d by rw [sub_smul]; abel]
    dsimp only [d]
    rw [smul_smul,← div_eq_mul_inv,smul_sub,sub_smul,one_smul]
    abel
  refine ⟨?_,?_,?_,hshape,?_⟩
  · intro n hn
    have hn0 : n≠0 := by omega
    have hn1 : n≠1 := by omega
    simp [W,oneDimDirichletAffineCorrectionInternal,hn0.symm,hn1.symm]
  · simp [hshape]
  · simp [hshape,(sub_pos.mpr hab).ne']
  · intro t
    apply (heatPolynomialModule_hasDerivAt_eval_internal W t).unique
    rw [funext hval]
    have h := (hasDerivAt_const t (l-a • d)).add ((hasDerivAt_id t).smul_const d)
    convert h using 1 <;> first | rfl | (funext x; rfl) | simpa only [one_smul,zero_add,d]

/-- Energy of the affine correction in the actual value and dual
derivative norms, integrated with physical Lebesgue measure. -/
theorem oneDimDirichletAffineCorrection_energy_internal (a b : ℝ) (hab : a<b) (l r : V)
    (J : V →L[ℝ] Y) (R : ℝ) (h : ‖J (r-l)‖≤R*(b-a)*‖r-l‖) :
    let W := oneDimDirichletAffineCorrectionInternal a b l r
    (∫ t in a..b,‖PolynomialModule.eval t W‖^2)+
      (∫ t in a..b,‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W))‖^2) ≤
      2*(1+R^2)*((b-a)*(‖l‖^2+‖r‖^2)) := by
  intro W
  obtain ⟨_,_,_,hval,hder⟩ := oneDimDirichletAffineCorrection_spec_internal a b hab l r
  let L := ‖l‖^2+‖r‖^2
  have hlen := sub_pos.mpr hab
  have hsum : (‖l‖+‖r‖)^2≤2*L := by dsimp only [L]; nlinarith only [sq_nonneg (‖l‖-‖r‖)]
  have hnorm (t : ℝ) (ht : t∈Icc a b) : ‖PolynomialModule.eval t W‖^2≤2*L := by
    let s := (t-a)/(b-a)
    have h0 : 0≤s := div_nonneg (sub_nonneg.mpr ht.1) hlen.le
    have h1 : s≤1 := (div_le_one hlen).mpr (sub_le_sub_right ht.2 _)
    rw [hval]
    apply (pow_le_pow_left₀ (norm_nonneg _) _ 2).trans hsum
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg h0]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ h0))
      (mul_le_of_le_one_left (norm_nonneg _) h1)
  have hc : Continuous (fun t => ‖PolynomialModule.eval t W‖^2) :=
    (continuous_iff_continuousAt.mpr fun t => (heatPolynomialModule_hasDerivAt_eval_internal W t).continuousAt).norm.pow 2
  have hvalI := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => 2*L) hab.le (hc.intervalIntegrable a b)
    (intervalIntegrable_const (b:=b) (a:=a)) hnorm
  rw [intervalIntegral.integral_const,smul_eq_mul] at hvalI
  have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hdelta : ‖r-l‖^2≤2*L := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le r l) 2).trans
    (by simpa only [add_comm ‖r‖ ‖l‖] using hsum)
  have hd : ‖J ((b-a)⁻¹ • (r-l))‖^2≤R^2*(2*L) := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hlen),mul_pow]
    have hb := mul_le_mul_of_nonneg_left hSq (sq_nonneg (b-a)⁻¹)
    calc
      _ ≤ _ := hb
      _ = R^2*‖r-l‖^2 := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdelta (sq_nonneg _)
  change (∫ t in a..b,‖PolynomialModule.eval t W‖^2)+(∫ t in a..b,‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (oneDimDirichletAffineCorrectionInternal a b l r)))‖^2) ≤ _
  simp_rw [hder]
  rw [intervalIntegral.integral_const,smul_eq_mul]
  exact (add_le_add hvalI (mul_le_mul_of_nonneg_left hd hlen.le)).trans_eq (by dsimp only [L]; ring)

end SpaceTimeOptimality.Optimality
