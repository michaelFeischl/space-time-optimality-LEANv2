module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialScalarGramLowerInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSearchPolynomialInverseInternal

/-! Degree-uniform-in-the-cell coercivity of the interval volume bubble
against the squared polynomial residual. -/

public section

open MeasureTheory Polynomial Set

namespace SpaceTimeOptimality.Optimality

private noncomputable def middleGram (p : ℕ) : ℝ :=
  (heatTemporalScalarGram_lower_internal p (1/4) (3/4) (by norm_num)).choose

private theorem middleGram_pos (p : ℕ) : 0<middleGram p :=
  (heatTemporalScalarGram_lower_internal p (1/4) (3/4) (by norm_num)).choose_spec.1

/-- A positive coercivity coefficient depending only on the polynomial
degree, common to every physical cell and every interval forest. -/
noncomputable def oneDimBubbleMassConstantInternal (p : ℕ) : ℝ := middleGram p/(16*((p:ℝ)+1)^2)

theorem oneDimBubbleMassConstant_pos_internal (p : ℕ) : 0<oneDimBubbleMassConstantInternal p :=
  div_pos (middleGram_pos p) (by positivity)

private theorem reference_mass (p : ℕ) (q : ℝ[X]) (hq : q.natDegree≤p) :
    oneDimBubbleMassConstantInternal p*(∫ x in (0:ℝ)..1,(q.eval x)^2) ≤
      ∫ x in (0:ℝ)..1,x*(1-x)*(q.eval x)^2 := by
  let c := fun i : Fin (p+1) => q.coeff i.val
  have hex (x : ℝ) : q.eval x=∑ i : Fin (p+1),x^i.val*c i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hq)]
    simpa only [c,mul_comm] using (Fin.sum_univ_eq_sum_range (fun i => q.coeff i*x^i) (p+1)).symm
  have hpoint (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : (q.eval x)^2≤((p:ℝ)+1)^2*‖c‖^2 := by
    have hterm (i : Fin (p+1)) : |x^i.val*c i|≤‖c‖ := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans (norm_le_pi_norm c i)
    have he : |q.eval x|≤((p:ℝ)+1)*‖c‖ := by
      rw [hex]
      exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hterm i)).trans_eq (by simp))
    simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hupper := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun _ => ((p:ℝ)+1)^2*‖c‖^2) zero_le_one
    ((q.continuous.pow 2).intervalIntegrable (0:ℝ) 1) intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at hupper
  have hmid := (heatTemporalScalarGram_lower_internal p (1/4) (3/4) (by norm_num)).choose_spec.2 c
  change middleGram p*‖c‖^2≤_ at hmid
  simp_rw [← hex] at hmid
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (1:ℝ)/4≤3/4)] at hmid
  let F := fun x : ℝ => x*(1-x)*(q.eval x)^2
  have hFc : Continuous F := (continuous_id.mul (continuous_const.sub continuous_id)).mul (q.continuous.pow 2)
  have hbound (x : ℝ) (hx : x∈Icc ((1:ℝ)/4) (3/4)) : (q.eval x)^2≤16*F x := by
    have hprod : (1:ℝ)/16≤x*(1-x) := by
      have tmp := mul_le_mul (show (1:ℝ)/4≤x from hx.1) (show (1:ℝ)/4≤1-x by linarith only [hx.2]) (by norm_num) (by linarith only [hx.1])
      linarith only [tmp]
    dsimp only [F]
    nlinarith only [mul_le_mul_of_nonneg_right hprod (sq_nonneg (q.eval x))]
  have hweighted := intervalIntegral.integral_mono_on (μ:=volume) (g:=fun x => 16*F x) (by norm_num : (1:ℝ)/4≤3/4)
    ((q.continuous.pow 2).intervalIntegrable _ _) ((hFc.const_mul 16).intervalIntegrable _ _) hbound
  rw [intervalIntegral.integral_const_mul] at hweighted
  have hn : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] F := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
    exact mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)) (sq_nonneg _)
  have hwhole := intervalIntegral.integral_mono_interval (a:=(1:ℝ)/4) (b:=3/4) (c:=0) (d:=1)
    (by norm_num) (by norm_num) (by norm_num) hn (hFc.intervalIntegrable _ _)
  have hmul := (mul_le_mul_of_nonneg_left hupper (oneDimBubbleMassConstant_pos_internal p).le)
  have hcoef : oneDimBubbleMassConstantInternal p * (((p:ℝ)+1)^2*‖c‖^2)=middleGram p*‖c‖^2/16 := by
    unfold oneDimBubbleMassConstantInternal
    field_simp <;> ring
  apply hmul.trans
  rw [hcoef]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((hmid.trans hweighted).trans ((mul_le_mul_of_nonneg_left hwhole (by norm_num : (0:ℝ)≤16)).trans_eq (mul_comm _ _)))

/-- Dimensionless quadratic bubble on a physical interval. -/
@[expose] noncomputable def SpatialInterval.cellBubblePolynomialInternal (c : SpatialInterval) : ℝ[X] :=
  C ((c.right-c.left)⁻¹^2)*(X-C c.left)*(C c.right-X)

theorem SpatialInterval.cellBubble_eval_internal (c : SpatialInterval) (x : ℝ) :
    c.cellBubblePolynomialInternal.eval x=((x-c.left)/(c.right-c.left))*((c.right-x)/(c.right-c.left)) := by
  simp only [cellBubblePolynomialInternal,eval_mul,eval_sub,eval_X,eval_C,div_eq_mul_inv]
  ring

/-- The genuine physical bubble on every leaf retains a positive,
degree-only proportion of the unweighted squared polynomial mass. -/
theorem SpatialInterval.cellBubble_mass_internal (c : SpatialInterval) (p : ℕ) (q : ℝ[X]) (hq : q.natDegree≤p) :
    oneDimBubbleMassConstantInternal p*(∫ x in c.left..c.right,(q.eval x)^2) ≤
      ∫ x in c.left..c.right,c.cellBubblePolynomialInternal.eval x*(q.eval x)^2 := by
  let h := c.right-c.left
  let A : ℝ[X] := C c.left+C h*X
  have hh : 0<h := sub_pos.mpr c.left_lt_right
  have hdeg : A.natDegree≤1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact (natDegree_C_mul_le h X).trans natDegree_X_le
  have hcomp := reference_mass p (q.comp A) ((natDegree_comp_le.trans (Nat.mul_le_mul hq hdeg)).trans_eq (Nat.mul_one _))
  have he (x : ℝ) : (q.comp A).eval x=q.eval (c.left+h*x) := by simp [A]
  simp_rw [he] at hcomp
  have hB (x : ℝ) : c.cellBubblePolynomialInternal.eval (c.left+h*x)=x*(1-x) := by
    rw [c.cellBubble_eval_internal]
    dsimp only [h]
    field_simp [ne_of_gt (sub_pos.mpr c.left_lt_right)]
    ring
  have scale (f : ℝ → ℝ) : h*(∫ x in (0:ℝ)..1,f (c.left+h*x))=∫ y in c.left..c.right,f y := by
    have hp := intervalIntegral.smul_integral_comp_add_mul (f:=f) (a:=(0:ℝ)) (b:=1) h c.left
    simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,show c.left+h=c.right by dsimp only [h]; ring] using hp
  rw [← scale (fun x => (q.eval x)^2),← scale (fun x => c.cellBubblePolynomialInternal.eval x*(q.eval x)^2)]
  simp_rw [hB]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hcomp hh.le

end SpaceTimeOptimality.Optimality
