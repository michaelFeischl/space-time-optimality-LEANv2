module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialScalarGramLowerInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal

/-! Time inverse estimates on actual physical slabs. The reference constant
depends only on the polynomial degree and is uniform over real Hilbert fibers. -/

public section

open Polynomial Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

private noncomputable def unitGram (k : ℕ) : ℝ :=
  (heatTemporalScalarGram_lower_internal k 0 1 zero_lt_one).choose

private theorem unitGram_pos (k : ℕ) : 0<unitGram k :=
  (heatTemporalScalarGram_lower_internal k 0 1 zero_lt_one).choose_spec.1

/-- A squared temporal inverse constant, common to all positive physical
slab lengths and all real Hilbert fibers. -/
noncomputable def heatTemporalInverseSquaredConstantInternal (k : ℕ) : ℝ :=
  ((k:ℝ)+1)^4/unitGram k

theorem heatTemporalInverseSquaredConstantInternal_pos (k : ℕ) :
    0<heatTemporalInverseSquaredConstantInternal k :=
  div_pos (by positivity) (unitGram_pos k)

private theorem unit_inverse (k : ℕ) (q : ℝ[X]) (hq : q.natDegree ≤ k) (x : ℝ) (hx : x∈Icc 0 1) :
    (q.derivative.eval x)^2 ≤ heatTemporalInverseSquaredConstantInternal k * ∫ t in (0:ℝ)..1,(q.eval t)^2 := by
  let c := fun i : Fin (k+1) => q.coeff i.val
  have hex (t : ℝ) : q.eval t=∑ i : Fin (k+1),t^i.val*c i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hq)]
    simpa only [c,mul_comm] using (Fin.sum_univ_eq_sum_range (fun i => q.coeff i * t^i) (k+1)).symm
  have hg := (heatTemporalScalarGram_lower_internal k 0 1 zero_lt_one).choose_spec.2 c
  change unitGram k*‖c‖^2 ≤ _ at hg
  simp_rw [← hex] at hg
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one] at hg
  have hder : q.derivative.eval x = ∑ i : Fin (k+1), c i * (i.val:ℝ) * x^(i.val-1) := by
    rw [Polynomial.derivative_eval,q.sum_over_range' (fun _ => by simp) (k+1) (Nat.lt_succ_iff.mpr hq)]
    exact (Fin.sum_univ_eq_sum_range (fun i => q.coeff i * (i:ℝ) * x^(i-1)) (k+1)).symm
  have hterm (i : Fin (k+1)) : |c i * (i.val:ℝ) * x^(i.val-1)| ≤ ‖c‖ * ((k:ℝ)+1) := by
    have hci : |c i| ≤ ‖c‖ := norm_le_pi_norm c i
    have hi : (i.val:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast i.isLt.le
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg i.val : (0:ℝ) ≤ i.val),abs_of_nonneg (pow_nonneg hx.1 (i.val-1))]
    have hmax : x^(i.val-1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    exact ((mul_le_mul_of_nonneg_left hmax (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (mul_one _)).trans
      (mul_le_mul hci hi (Nat.cast_nonneg _) (norm_nonneg _))
  have hd : |q.derivative.eval x| ≤ ((k:ℝ)+1)^2*‖c‖ := by
    rw [hder]
    calc
      _ ≤ ∑ i : Fin (k+1), |c i*(i.val:ℝ)*x^(i.val-1)| := Finset.abs_sum_le_sum_abs .. 
      _ ≤ ∑ _ : Fin (k+1), ‖c‖*((k:ℝ)+1) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp; ring
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow,← pow_mul] at hh
  exact hh.trans (by
    change ((k:ℝ)+1)^4*‖c‖^2 ≤ (((k:ℝ)+1)^4/unitGram k)*_
    calc
      _ = (((k:ℝ)+1)^4/unitGram k)*(unitGram k*‖c‖^2) := by field_simp [(unitGram_pos k).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (heatTemporalInverseSquaredConstantInternal_pos k).le)

private theorem scalar_eval (p : PolynomialModule ℝ ℝ) (t : ℝ) :
    (PolynomialModule.equivPolynomial p).eval t = PolynomialModule.eval t p := by
  simp only [Polynomial.eval_eq_sum,PolynomialModule.eval]
  change p.coeff.sum (fun e a => a*t^e) = p.coeff.sum (fun e a => t^e • a)
  simp [smul_eq_mul,mul_comm]

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private theorem eval_cont (p : PolynomialModule ℝ Z) : Continuous (fun t => PolynomialModule.eval t p) :=
  continuous_iff_continuousAt.mpr (fun t => (heatPolynomialModule_hasDerivAt_eval_internal p t).continuousAt)

/-- The derivative at each physical time, including both endpoints, is
controlled by the physical time integral of the squared polynomial norm. -/
theorem heatPolynomialModule_derivative_pointwise_inverse_internal (a b : ℝ) (hab : a<b) (k : ℕ)
    (P : PolynomialModule ℝ Z) (hp : ∀ n,k<n → P.coeff n=0) (t : ℝ) (ht : t∈Icc a b) :
    (b-a)^3*‖PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)‖^2 ≤
      heatTemporalInverseSquaredConstantInternal k * ∫ s in a..b, ‖PolynomialModule.eval s P‖^2 := by
  let D := PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)
  let h := b-a
  have hh : 0<h := sub_pos.mpr hab
  have hInt : 0 ≤ ∫ s in a..b, ‖PolynomialModule.eval s P‖^2 :=
    intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  by_cases hzero : D=0
  · change h^3*‖D‖^2 ≤ _
    rw [hzero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (heatTemporalInverseSquaredConstantInternal_pos k).le hInt
  let v := (‖D‖⁻¹:ℝ) • D
  have hn := norm_ne_zero_iff.mpr hzero
  have hv : ‖v‖=1 := by simp [v,norm_smul,hn]
  let G := innerSL ℝ v
  let q := PolynomialModule.equivPolynomial (PolynomialModule.map ℝ G.toLinearMap P)
  have hq : q.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => by
    change ⟪v,P.coeff n⟫_ℝ=0
    rw [hp n hn,inner_zero_right])
  have hval (s : ℝ) : q.eval s=G (PolynomialModule.eval s P) :=
    (scalar_eval _ s).trans (PolynomialModule.eval_map ℝ G.toLinearMap P s)
  have hqd : q.derivative.eval t = ‖D‖ := by
    have h1 := q.hasDerivAt t
    simp_rw [hval] at h1
    have h2 := G.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal P t)
    have he := h1.unique h2
    change q.derivative.eval t=⟪v,D⟫_ℝ at he
    rw [he,show ⟪v,D⟫_ℝ=‖D‖⁻¹*‖D‖^2 by simp [v,real_inner_smul_left]]
    field_simp
  let A : ℝ[X] := C h*X+C a
  let x := (t-a)/h
  have hx : x∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,(div_le_one hh).mpr (sub_le_sub_right ht.2 a)⟩
  have hxv : a+h*x=t := by dsimp only [x]; field_simp; ring
  have hdeg : (q.comp A).natDegree ≤ k := by rw [natDegree_comp,show A.natDegree=1 from natDegree_linear hh.ne',mul_one]; exact hq
  have heval (s : ℝ) : A.eval s=a+h*s := by simp [A,add_comm]
  have hder : (q.comp A).derivative.eval x=h*‖D‖ := by
    rw [derivative_comp,eval_mul,eval_comp,heval,hxv,hqd]
    simp [A]
  have hpu := unit_inverse k (q.comp A) hdeg x hx
  rw [hder,mul_pow] at hpu
  have hvec : (∫ s in (0:ℝ)..1,((q.comp A).eval s)^2) ≤ ∫ s in (0:ℝ)..1,‖PolynomialModule.eval (a+h*s) P‖^2 := by
    have hqc : Continuous (fun s : ℝ => (q.comp A).eval s) :=
      continuous_iff_continuousAt.mpr (fun s => ((q.comp A).hasDerivAt s).continuousAt)
    apply intervalIntegral.integral_mono_on zero_le_one ((hqc.pow 2).intervalIntegrable ..)
      ((((eval_cont P).comp (continuous_const.add (continuous_const.mul continuous_id))).norm.pow 2).intervalIntegrable ..)
    intro s _
    change ((q.comp A).eval s)^2 ≤ ‖PolynomialModule.eval (a+h*s) P‖^2
    rw [eval_comp,heval,hval,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    change |inner ℝ v (PolynomialModule.eval (a+h*s) P)| ≤ ‖PolynomialModule.eval (a+h*s) P‖
    simpa only [hv,one_mul] using abs_real_inner_le_norm v (PolynomialModule.eval (a+h*s) P)
  have hscaled := mul_le_mul_of_nonneg_left (hpu.trans (mul_le_mul_of_nonneg_left hvec (heatTemporalInverseSquaredConstantInternal_pos k).le)) hh.le
  have hint := intervalIntegral.smul_integral_comp_add_mul (f := fun s => ‖PolynomialModule.eval s P‖^2) (a := (0:ℝ)) (b := 1) h a
  simp only [smul_eq_mul,mul_zero,add_zero,mul_one,show a+h=b by dsimp [h]; ring] at hint
  change h^3*‖D‖^2 ≤ _
  calc
    _ = h*(h^2*‖D‖^2) := by ring
    _ ≤ _ := hscaled
    _ = _ := by rw [mul_left_comm,hint]

private theorem physical_norm (a b : ℝ) (hab : a<b) (Q : PolynomialModule ℝ Z) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab Q‖^2 = ∫ t in a..b, ‖PolynomialModule.eval t Q‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab).coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : Z => ‖z‖^2) ht

/-- The slab length times the L² time derivative is controlled uniformly in
the space, interval position and interval length. -/
theorem heatPolynomialModule_derivative_L2_inverse_internal (a b : ℝ) (hab : a<b) (k : ℕ)
    (P : PolynomialModule ℝ Z) (hp : ∀ n,k<n → P.coeff n=0) :
    (b-a)^2 * ‖heatPolynomialModule_evalLp_Ioc_internal a b hab (heatPolynomialModuleDerivativeInternal P)‖^2 ≤
      heatTemporalInverseSquaredConstantInternal k * ‖heatPolynomialModule_evalLp_Ioc_internal a b hab P‖^2 := by
  let D := heatPolynomialModuleDerivativeInternal P
  let h := b-a
  have hh : 0<h := sub_pos.mpr hab
  rw [physical_norm,physical_norm]
  have hsum := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => h^3*‖PolynomialModule.eval t D‖^2)
    (g := fun _ => heatTemporalInverseSquaredConstantInternal k*∫ t in a..b,‖PolynomialModule.eval t P‖^2) hab.le ((continuous_const.mul ((eval_cont D).norm.pow 2)).intervalIntegrable ..)
    intervalIntegrable_const (fun t ht => heatPolynomialModule_derivative_pointwise_inverse_internal a b hab k P hp t ht)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul] at hsum
  change h^2 * (∫ t in a..b, ‖PolynomialModule.eval t D‖^2) ≤ _
  apply le_of_mul_le_mul_left ?_ hh
  calc
    h*(h^2 * ∫ t in a..b, ‖PolynomialModule.eval t D‖^2) = h^3 * ∫ t in a..b, ‖PolynomialModule.eval t D‖^2 := by ring
    _ ≤ _ := hsum

/-- The weak spatial pivot and the temporal inverse inequality control the
physical H-valued derivative by the two pieces of the parabolic graph norm.
Every integral is over the same actual slab. -/
theorem heatSpatialH10Polynomial_derivative_graph_energy_internal
    (n : {d : ℕ // 0<d}) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (a b : ℝ) (hab : a<b) (k : ℕ) (P : PolynomialModule ℝ (SpatialH10 n Ω)) (hp : ∀ j,k<j → P.coeff j=0) :
    let D := fun s => PolynomialModule.eval s (heatPolynomialModuleDerivativeInternal P)
    let H := spatialH10ValueContinuousInternal n Ω
    let V' := (spatialGelfandPivotCLMInternal n Ω).comp H
    (b-a) * (∫ s in a..b, ‖H (D s)‖^2) ≤
      ((∫ s in a..b, ‖V' (D s)‖^2) +
        heatTemporalInverseSquaredConstantInternal k * ∫ s in a..b, ‖PolynomialModule.eval s P‖^2)/2 := by
  intro D H F
  let h := b-a
  have hh : 0<h := sub_pos.mpr hab
  have hpoint (s : ℝ) : 2*h*‖H (D s)‖^2 ≤ ‖F (D s)‖^2 + h^2*‖D s‖^2 := by
    have he : (show SpatialH10 n Ω →L[ℝ] ℝ from F (D s)) (D s) = ‖H (D s)‖^2 := by
      exact (spatialGelfandPivotCLMInternal_apply_apply n Ω (H (D s)) (D s)).trans
        ((congrArg (inner ℝ (H (D s))) (spatialH10ValueContinuousInternal_apply n Ω (D s)).symm).trans
          (real_inner_self_eq_norm_sq _))
    have hb := (show SpatialH10 n Ω →L[ℝ] ℝ from F (D s)).le_opNorm (D s)
    rw [Real.norm_eq_abs,he,abs_of_nonneg (sq_nonneg _)] at hb
    change ‖H (D s)‖^2 ≤ ‖F (D s)‖*‖D s‖ at hb
    have hmul := mul_le_mul_of_nonneg_left hb hh.le
    nlinarith only [hmul,sq_nonneg (‖F (D s)‖-h*‖D s‖)]
  have hc : Continuous D := eval_cont _
  have hF := (F.continuous.comp hc).norm.pow 2
  have hH := (H.continuous.comp hc).norm.pow 2
  have hD := hc.norm.pow 2
  have hi := intervalIntegral.integral_mono_on (μ := volume) (f := fun s => 2*h*‖H (D s)‖^2)
    (g := fun s => ‖F (D s)‖^2+h^2*‖D s‖^2) hab.le ((continuous_const.mul hH).intervalIntegrable ..)
    ((hF.add (continuous_const.mul hD)).intervalIntegrable ..) (fun s _ => hpoint s)
  have hFI : IntervalIntegrable (fun s => ‖F (D s)‖^2) volume a b := hF.intervalIntegrable ..
  have hDI : IntervalIntegrable (fun s => h^2*‖D s‖^2) volume a b := (continuous_const.mul hD).intervalIntegrable ..
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hFI hDI,intervalIntegral.integral_const_mul] at hi
  have hinv := heatPolynomialModule_derivative_L2_inverse_internal a b hab k P hp
  rw [physical_norm,physical_norm] at hinv
  change h^2*(∫ s in a..b,‖D s‖^2) ≤ _ at hinv
  change h*(∫ s in a..b,‖H (D s)‖^2) ≤ _
  linarith only [hi,hinv]

end SpaceTimeOptimality.Optimality
