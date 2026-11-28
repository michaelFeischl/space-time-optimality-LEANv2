module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLeafMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10SmoothDensity
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphPoincareNorm
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwiseDegreeLE
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLipschitzExteriorBalls
import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! Comparison of local polynomial values at a common vertex in the plane.
The estimates use translation of smooth tests on the full plane, including
tests whose supports approach the boundary of the physical domain. -/

public section

open Set MeasureTheory Metric TopologicalSpace Filter
open scoped Topology

namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem unit_integral_sq (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ t in (0:ℝ)..1, f t)^2 ≤ ∫ t in (0:ℝ)..1, (f t)^2 := by
  let m := ∫ t in (0:ℝ)..1, f t
  have h := intervalIntegral.integral_nonneg (μ:=volume) (a:= (0:ℝ)) (b:=1) zero_le_one
    (f:=fun t => (f t-m)^2) (fun t _ => sq_nonneg _)
  have e (t) : (f t-m)^2 = (f t)^2 - (2*m)*f t + m^2 := by ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_add (f:=fun t => (f t)^2-(2*m)*f t) (g:=fun _ => m^2) (((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable ..)
    intervalIntegrable_const, intervalIntegral.integral_sub (f:=fun t => (f t)^2) (g:=fun t => (2*m)*f t) ((hf.pow 2).intervalIntegrable ..)
    ((continuous_const.mul hf).intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at h
  change m^2 ≤ _
  change 0 ≤ (∫ t in (0:ℝ)..1, (f t)^2) - (2*m)*m + (1-0) • m^2 at h
  rw [sub_zero,one_smul] at h
  linarith only [h]

/-- The zero extension of a smooth spatial test satisfies the full-plane
translation estimate with constant one. -/
theorem plane_test_translation_energy (Ω : Opens NVBPlane) (φ : TestFunction Ω ℝ ⊤)
    (h : NVBPlane) :
    (∫ x : NVBPlane, (φ (x+h)-φ x)^2) ≤
      ‖h‖^2 * ∫ x : NVBPlane, ‖gradient (φ : NVBPlane → ℝ) x‖^2 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let g (x : NVBPlane) := ‖gradient (φ : NVBPlane → ℝ) x‖^2
  have gradC : Continuous (gradient (φ : NVBPlane → ℝ)) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have gc : Continuous g := gradC.norm.pow 2
  have gradS : HasCompactSupport (gradient (φ : NVBPlane → ℝ)) := by
    unfold gradient
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have gi : Integrable g := gc.integrable_of_hasCompactSupport (gradS.comp_left (g:=fun z : NVBPlane => ‖z‖^2) (by simp))
  let H (x : NVBPlane) (t : ℝ) := g (x+t • h)
  have shiftI (t : ℝ) : Integrable (fun x => H x t) :=
    (measurePreserving_add_right volume (t • h)).integrable_comp_of_integrable gi
  have shift (t : ℝ) : (∫ x, H x t) = ∫ x, g x :=
    (measurePreserving_add_right volume (t • h)).integral_comp (Homeomorph.addRight _).isClosedEmbedding.measurableEmbedding g
  have Hc : Continuous (Function.uncurry H) := gc.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  have HInt : Integrable (Function.uncurry H) (volume.prod μ) := by
    apply (integrable_prod_iff' Hc.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall shiftI,?_⟩
    have he (t) : (∫ x, ‖H x t‖) = ∫ x, g x := by
      have hn (x) : ‖H x t‖=H x t := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hn,shift]
    change Integrable (fun t => ∫ x, ‖H x t‖) μ
    simp_rw [he]
    exact integrable_const _
  have point (x : NVBPlane) : (φ (x+h)-φ x)^2 ≤ ‖h‖^2 * ∫ t, H x t ∂μ := by
    let D (t : ℝ) := fderiv ℝ (φ : NVBPlane → ℝ) (x+t • h) h
    have dc : Continuous D := ((φ.contDiff.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hs (t : ℝ) : HasDerivAt (fun s : ℝ => φ (x+s • h)) (D t) t := by
      have curve := ((hasDerivAt_id t).smul_const h).const_add x
      simpa only [Function.comp_def,id_eq,one_smul,D] using
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t curve
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= (0:ℝ)) (b:=1)
      (fun t _ => hs t) (dc.intervalIntegrable ..)
    simp only [one_smul,zero_smul,add_zero] at ftc
    rw [←ftc]
    apply (unit_integral_sq D dc).trans
    rw [← intervalIntegral.integral_of_le (a:=(0:ℝ)) (b:=1) zero_le_one,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one ((dc.pow 2).intervalIntegrable ..)
      ((continuous_const.mul (gc.comp (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable ..)
    intro t _
    have e : D t = inner ℝ (gradient (φ : NVBPlane → ℝ) (x+t • h)) h := (inner_gradient_left ..).symm
    change (D t)^2 ≤ ‖h‖^2 * ‖gradient (φ : NVBPlane → ℝ) (x+t • h)‖^2
    rw [e,← sq_abs,← mul_pow,mul_comm ‖h‖]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ..) 2
  have fi : MemLp (φ : NVBPlane → ℝ) 2 volume :=
    φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have translated := fi.comp_measurePreserving (measurePreserving_add_right volume h)
  have diff : MemLp (fun x : NVBPlane => φ (x+h)-φ x) 2 volume := translated.sub fi
  have bound := integral_mono ((memLp_two_iff_integrable_sq diff.aestronglyMeasurable).1 diff)
    (HInt.integral_prod_left.const_mul (‖h‖^2)) point
  apply bound.trans_eq
  rw [integral_const_mul]
  change ‖h‖^2 * (∫ x, ∫ t, H x t ∂μ) = ‖h‖^2 * ∫ x, g x
  rw [integral_integral_swap HInt]
  simp_rw [shift]
  simp [μ]

/-- Integral of the zero-extended spatial value over a physical ball. -/
private noncomputable def ballIntegral (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (c : NVBPlane) (r : ℝ) :
    SpatialH10 n₂ Ω →L[ℝ] ℝ :=
  let μ := volume.restrict (Ω : Set NVBPlane)
  let one : Lp ℝ 2 μ := indicatorConstLp 2 measurableSet_ball
    (measure_ball_lt_top (μ:=μ) (x:=c) (r:=r)).ne (1 : ℝ)
  (innerSL ℝ one).comp (spatialH10ValueContinuousInternal n₂ Ω)

private theorem ballIntegral_eq (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (c : NVBPlane) (r : ℝ)
    (u : SpatialH10 n₂ Ω) : ballIntegral Ω c r u =
      ∫ x in ball c r, (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x ∂volume.restrict (Ω : Set NVBPlane) := by
  apply L2.inner_indicatorConstLp_one

private theorem smooth_ballIntegral (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (c : NVBPlane) (r : ℝ)
    (u : SpatialH10 n₂ Ω) (φ : SpatialTestFunction n₂ Ω)
    (hf : (u.value.val,u.gradient n₂ Ω) = spatialSmoothGraph n₂ Ω φ) :
    ballIntegral Ω c r u = ∫ x in ball c r, ((show TestFunction Ω ℝ ⊤ from φ) x : ℝ) := by
  let ψ : TestFunction Ω ℝ ⊤ := φ
  let μ := volume.restrict (Ω : Set NVBPlane)
  have hv : (⇑(show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val)) =ᵐ[μ] ψ := by
    rw [show u.value.val = (spatialSmoothGraph n₂ Ω φ).1 from congrArg Prod.fst hf]
    exact (ψ.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) ψ.hasCompactSupport).coeFn_toLp
  rw [ballIntegral_eq,integral_congr_ae (hv.filter_mono (ae_mono Measure.restrict_le_self)),
    Measure.restrict_comm measurableSet_ball]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ψ.zero_on_compl hx

/-- The difference between the integrals over two translated balls is bounded
by the displacement times the square root of the ball area and the H¹₀
energy norm. In both balls the integral uses the zero extension. -/
theorem planeH10_translated_ball_integral_le (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (c h : NVBPlane) (r : ℝ)
    (u : SpatialH10 n₂ Ω) :
    |(∫ x in ball (c+h) r, (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x ∂volume.restrict (Ω : Set NVBPlane)) -
      ∫ x in ball c r, (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x ∂volume.restrict (Ω : Set NVBPlane)| ≤
        Real.sqrt (volume.real (ball c r)) * ‖h‖ * ‖u‖ := by
  rw [←ballIntegral_eq,←ballIntegral_eq]
  let C := Real.sqrt (volume.real (ball c r)) * ‖h‖
  let s := {v : SpatialH10 n₂ Ω | |ballIntegral Ω (c+h) r v-ballIntegral Ω c r v| ≤ C*‖v‖}
  have closed : IsClosed s := isClosed_le
    (((ballIntegral Ω (c+h) r).continuous.sub (ballIntegral Ω c r).continuous).abs)
    (continuous_const.mul continuous_norm)
  apply (spatialH10_smoothGraph_dense n₂ Ω).induction (P:=fun v => v ∈ s) _ closed u
  intro v hv
  obtain ⟨φ,hφ⟩ := hv
  let ψ : TestFunction Ω ℝ ⊤ := φ
  let f (x : NVBPlane) := ψ (x+h) - ψ x
  have hf : MemLp f 2 volume := by
    have mem : MemLp (ψ : NVBPlane → ℝ) 2 volume := ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport
    exact (mem.comp_measurePreserving (measurePreserving_add_right volume h)).sub mem
  let f₂ := hf.toLp f
  let B := ball c r
  let one : Lp ℝ 2 volume := indicatorConstLp 2 measurableSet_ball (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r)).ne 1
  have ind : ‖one‖ = Real.sqrt (volume.real B) := by
    rw [show ‖one‖ = _ from norm_indicatorConstLp (by norm_num : (2:ENNReal)≠0) (by norm_num : (2:ENNReal)≠⊤),
      Real.sqrt_eq_rpow]
    norm_num [B]
  have fg : (∫ x, ‖gradient (ψ : NVBPlane → ℝ) x‖^2) = ‖v‖^2 := by
    rw [spatialTestFunction_gradient_integral_sq_eq_restrict n₂ Ω ψ,
      spatialH10_norm_eq_gradientNorm, SpatialH10.gradientNorm]
    have gr : v.gradient n₂ Ω = (spatialSmoothGraph n₂ Ω φ).2 := congrArg Prod.snd hφ
    rw [gr,← real_inner_self_eq_norm_sq]
    simpa only [real_inner_self_eq_norm_sq] using (spatialSmoothGraph_gradient_inner_eq_integral n₂ Ω φ φ).symm
  have fn : ‖f₂‖ ≤ ‖h‖*‖v‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow,←fg,←real_inner_self_eq_norm_sq f₂,L2.inner_def]
    apply le_trans _ (plane_test_translation_energy Ω ψ h)
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x he
    exact (real_inner_self_eq_norm_sq _).trans (by rw [he,Real.norm_eq_abs,sq_abs])
  have shift := (measurePreserving_add_right volume h).setIntegral_preimage_emb
    (Homeomorph.addRight h).isClosedEmbedding.measurableEmbedding (ψ : NVBPlane → ℝ) (ball (c+h) r)
  have pre : (fun x : NVBPlane => x+h) ⁻¹' ball (c+h) r = B := by
    ext x
    simp only [B,mem_preimage,mem_ball,dist_eq_norm,add_sub_add_right_eq_sub]
  rw [pre] at shift
  have eq : ballIntegral Ω (c+h) r v-ballIntegral Ω c r v=inner ℝ one f₂ := by
    rw [smooth_ballIntegral Ω _ _ v φ hφ,smooth_ballIntegral Ω _ _ v φ hφ,←shift,
      L2.inner_indicatorConstLp_one, ← integral_sub]
    · exact integral_congr_ae ((hf.coeFn_toLp).symm.filter_mono (ae_mono Measure.restrict_le_self))
    · exact (ψ.continuous.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_of_subset_isCompact
        (isCompact_closedBall c r) measurableSet_ball ball_subset_closedBall measure_ball_lt_top.ne
    · exact ψ.continuous.continuousOn.integrableOn_of_subset_isCompact
        (isCompact_closedBall c r) measurableSet_ball ball_subset_closedBall measure_ball_lt_top.ne
  change |ballIntegral Ω (c+h) r v - ballIntegral Ω c r v| ≤ C*‖v‖
  rw [eq]
  apply (abs_real_inner_le_norm ..).trans
  rw [ind,mul_assoc]
  exact mul_le_mul_of_nonneg_left fn (Real.sqrt_nonneg _)

private noncomputable def scale (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem scale_pos (n : ℕ) : 0<scale n := by dsimp [scale]; positivity
private theorem scale_le_one (n : ℕ) : scale n ≤ 1 := by
  dsimp [scale]; exact one_div_le_one_div_of_le zero_lt_one (by linarith [Nat.cast_nonneg (α:=ℝ) n]) |>.trans_eq (one_div_one)
private theorem scale_zero : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def shrinkingBall (z d : NVBPlane) (R : ℝ) (n : ℕ) :=
  ball (z+scale n • d) (scale n*R)

private theorem area_shrinkingBall (z d : NVBPlane) (R : ℝ) (n : ℕ) :
    volume.real (shrinkingBall z d R n) = (scale n)^2 * volume.real (ball (0:NVBPlane) R) := by
  rw [measureReal_def,shrinkingBall,Measure.addHaar_ball_mul_of_pos volume _ (scale_pos n),
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

private theorem shrinking_mean (z d : NVBPlane) {R : ℝ} (hR : 0<R) (f : NVBPlane → ℝ) (hf : Continuous f) :
    Tendsto (fun n => (volume.real (shrinkingBall z d R n))⁻¹ * ∫ x in shrinkingBall z d R n, f x)
      atTop (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x:=z)) (ε/2) (half_pos hε)
  have small : ∀ᶠ n in atTop, scale n*(R+‖d‖)<δ := by
    exact (show Tendsto (fun n => scale n*(R+‖d‖)) atTop (𝓝 0) by simpa using scale_zero.mul_const (R+‖d‖)).eventually_lt_const hδ
  filter_upwards [small] with n hn
  let S := shrinkingBall z d R n
  have hA : 0<volume.real S := ENNReal.toReal_pos (measure_ball_pos _ _ (mul_pos (scale_pos n) hR)).ne' measure_ball_lt_top.ne
  have nearS (x : NVBPlane) (hx : x ∈ S) : ‖f x - f z‖ ≤ ε/2 := by
    apply le_of_lt
    apply near
    have hc : dist (z+scale n • d) z = scale n*‖d‖ := by
      simp only [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (scale_pos n).le]
    have e := dist_triangle x (z+scale n • d) z
    change dist x (z+scale n • d)<scale n*R at hx
    rw [hc] at e
    linarith only [e,hx,hn]
  have hi : IntegrableOn f S volume := hf.continuousOn.integrableOn_of_subset_isCompact
    (isCompact_closedBall _ _) measurableSet_ball ball_subset_closedBall measure_ball_lt_top.ne
  have bound := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun x => f x - f z) (s:=S)
    measure_ball_lt_top nearS
  rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,smul_eq_mul] at bound
  change |(volume.real S)⁻¹*(∫ x in S, f x)-f z| < ε
  have eq : (volume.real S)⁻¹*(∫ x in S, f x)-f z =
      (volume.real S)⁻¹*((∫ x in S, f x)-volume.real S*f z) := by field_simp
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr hA)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (inv_pos.mpr hA).le)
  rw [mul_left_comm,inv_mul_cancel₀ hA.ne',mul_one]
  exact half_lt_self hε

/-- On congruent balls shrinking homothetically towards the same point, the
difference of the two mean values of an H¹₀ function tends to zero. The
normalization is the full ball area, including for balls outside the domain. -/
private theorem shrinking_integrals (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (z d e : NVBPlane) {R : ℝ} (hR : 0<R)
    (u : SpatialH10 n₂ Ω) :
    let A := volume.real (ball (0:NVBPlane) R)
    let m := fun n => (scale n)^2*A
    Tendsto (fun n => (m n)⁻¹*(ballIntegral Ω (z+scale n • e) (scale n*R) u -
      ballIntegral Ω (z+scale n • d) (scale n*R) u)) atTop (𝓝 0) := by
  intro A m
  have hA : 0 < A := ENNReal.toReal_pos (measure_ball_pos _ _ hR).ne' measure_ball_lt_top.ne
  have hm (n) : 0<m n := mul_pos (sq_pos_of_pos (scale_pos n)) hA
  let L (n) : SpatialH10 n₂ Ω →L[ℝ] ℝ := (m n)⁻¹ •
    (ballIntegral Ω (z+scale n • e) (scale n*R) - ballIntegral Ω (z+scale n • d) (scale n*R))
  let K : NNReal := ⟨Real.sqrt A*‖e-d‖/A,div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hA.le⟩
  have bound (n) (v : SpatialH10 n₂ Ω) : ‖L n v‖ ≤ K.val*‖v‖ := by
    let s := scale n
    let shift := s • (e-d)
    have centers : z+s • d+shift=z+s • e := by dsimp [shift]; rw [smul_sub]; abel
    have h := planeH10_translated_ball_integral_le Ω (z+s • d) shift (s*R) v
    rw [centers,←ballIntegral_eq,←ballIntegral_eq] at h
    change _ ≤ Real.sqrt (volume.real (shrinkingBall z d R n)) * ‖s • (e-d)‖*‖v‖ at h
    rw [area_shrinkingBall,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (scale_pos n).le,
      norm_smul,Real.norm_of_nonneg (scale_pos n).le] at h
    change |(m n)⁻¹ * _| ≤ _
    rw [abs_mul,abs_of_pos (inv_pos.mpr (hm n))]
    apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr (hm n)).le).trans_eq
    change (s^2*A)⁻¹*(s*Real.sqrt A*(s*‖e-d‖)*‖v‖) = (Real.sqrt A*‖e-d‖/A)*‖v‖
    field_simp [show s ≠ 0 from (scale_pos n).ne']
  have lip (n) : LipschitzWith K (L n) := (L n).lipschitzWith.weaken
    (show ‖L n‖ ≤ K.val from (L n).opNorm_le_bound K.property (bound n))
  have closed : IsClosed {v : SpatialH10 n₂ Ω | Tendsto (fun n => L n v) atTop (𝓝 (0 : ℝ))} :=
    (LipschitzWith.uniformEquicontinuous (fun n => ⇑(L n)) K lip).equicontinuous.isClosed_setOfPred_tendsto
      (continuous_const (y:= (0:ℝ)))
  change Tendsto (fun n => L n u) atTop (𝓝 0)
  refine (spatialH10_smoothGraph_dense n₂ Ω).induction (P:=fun v => Tendsto (fun n => L n v) atTop (𝓝 0)) ?_ closed u
  intro v hv
  obtain ⟨φ,hφ⟩ := hv
  let ψ : TestFunction Ω ℝ ⊤ := φ
  have result := (shrinking_mean z e hR ψ ψ.continuous).sub (shrinking_mean z d hR ψ ψ.continuous)
  rw [sub_self] at result
  apply result.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    change _ = (m n)⁻¹ * (ballIntegral Ω _ _ v - ballIntegral Ω _ _ v)
    rw [smooth_ballIntegral Ω _ _ v φ hφ,smooth_ballIntegral Ω _ _ v φ hφ,mul_sub,
      area_shrinkingBall,area_shrinkingBall]
    rfl

private theorem shrinking_subset {K : Set NVBPlane} (cv : Convex ℝ K) {z c : NVBPlane}
    (hz : z ∈ K) {R : ℝ} (hball : ball c R ⊆ K) (n : ℕ) :
    shrinkingBall z (c-z) R n ⊆ K := by
  let s := scale n
  let b := z+s • (c-z)
  have hs : 0<s := scale_pos n
  intro x hx
  change dist x b<s*R at hx
  let y := c+s⁻¹ • (x-b)
  have hy : y ∈ ball c R := by
    rw [mem_ball,dist_eq_norm]
    change ‖c+s⁻¹ • (x-b)-c‖ < R
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le]
    exact (inv_mul_lt_iff₀ hs).mpr hx
  have hxy : (1-s) • z+s • y=x := by
    dsimp only [y,b]
    rw [smul_add,smul_smul,mul_inv_cancel₀ hs.ne',one_smul,sub_smul,one_smul,smul_sub]
    abel
  rw [←hxy]
  exact cv hz (hball hy) (sub_nonneg.mpr (scale_le_one n)) hs.le (by ring)

private theorem local_limit
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (u : SpatialH10 n₂ Ω) (z : NVBPlane) {R : ℝ} (hR : 0<R)
    (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes) (hz : z ∈ (a.nodeTriangle t).triangle.closedInterior)
    (c : NVBPlane) (dom : ball c R ⊆ (a.nodeTriangle t).triangle.closedInterior)
    (f : NVBPlane → ℝ) (cf : Continuous f)
    (eq : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior] f) :
    Tendsto (fun n => ((scale n)^2*volume.real (ball (0:NVBPlane) R))⁻¹ *
      ballIntegral Ω (z+scale n • (c-z)) (scale n*R) u) atTop (𝓝 (f z)) := by
  let K (t : PlaneNVBNode r) := (a.nodeTriangle t).triangle.closedInterior
  let mass (n) := (scale n)^2*volume.real (ball (0:NVBPlane) R)
  have cv : Convex ℝ (K t) := by
    change Convex ℝ (a.nodeTriangle t).triangle.closedInterior
    rw [← (a.nodeTriangle t).triangle.convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _
  apply (shrinking_mean z (c-z) hR f cf).congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [area_shrinkingBall,ballIntegral_eq]
  apply congrArg ((mass n)⁻¹ * ·)
  let S := shrinkingBall z (c-z) R n
  have hS : S ⊆ K t := shrinking_subset cv hz dom n
  have hrest : volume.restrict S ≤ volume.restrict (Ω : Set NVBPlane) :=
    (Measure.restrict_mono_set volume hS).trans (M.leaf_volume_restrict_le_domain_internal t ht)
  have eqμ : (volume.restrict (Ω : Set NVBPlane)).restrict S = volume.restrict S := by
    apply le_antisymm (Measure.restrict_mono_measure Measure.restrict_le_self _)
    calc
      _ = (volume.restrict S).restrict S := (Measure.restrict_restrict_of_subset Subset.rfl).symm
      _ ≤ _ := Measure.restrict_mono_measure hrest S
  change (∫ x in S, f x) = ∫ x in S, (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x ∂volume.restrict (Ω : Set NVBPlane)
  rw [eqμ]
  exact integral_congr_ae (eq.symm.filter_mono (ae_mono (Measure.restrict_mono_set volume hS)))

/-- Polynomial representatives of a single planar H¹₀ value coincide at
every common point of two closed mesh triangles, even if the two triangles
meet only at one vertex. -/
theorem PlaneNVBMeshV2.cell_polynomials_eq_at_common_point
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (u : SpatialH10 n₂ Ω) (l m : PlaneNVBNode r)
    (hl : l ∈ M.val.leafNodes) (hm : m ∈ M.val.leafNodes)
    (q w : MvPolynomial (Fin 2) ℝ) (z : NVBPlane)
    (hql : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x) =ᵐ[volume.restrict (a.nodeTriangle l).triangle.closedInterior]
      fun x => MvPolynomial.eval (fun j => x j) q)
    (hwm : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x) =ᵐ[volume.restrict (a.nodeTriangle m).triangle.closedInterior]
      fun x => MvPolynomial.eval (fun j => x j) w)
    (hzl : z ∈ (a.nodeTriangle l).triangle.closedInterior)
    (hzm : z ∈ (a.nodeTriangle m).triangle.closedInterior) :
    MvPolynomial.eval (fun j => z j) q = MvPolynomial.eval (fun j => z j) w := by
  let K (t : PlaneNVBNode r) := (a.nodeTriangle t).triangle.closedInterior
  have inscribed (t) (ht : t ∈ M.val.leafNodes) : ∃ c : NVBPlane, ∃ R : ℝ, 0<R ∧ ball c R ⊆ K t := by
    obtain ⟨c,hc⟩ := (M.cell_interior_nonempty_subset_domain_internal t ht).1
    obtain ⟨R,hR,subset⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
    exact ⟨c,R,hR,subset.trans interior_subset⟩
  obtain ⟨c,Rc,hRc,domc⟩ := inscribed l hl
  obtain ⟨d,Rd,hRd,domd⟩ := inscribed m hm
  let R := min Rc Rd
  have hR : 0<R := lt_min hRc hRd
  let F (p : MvPolynomial (Fin 2) ℝ) (x : NVBPlane) := MvPolynomial.eval (fun j => x j) p
  have cf (p) : Continuous (F p) := p.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have Hl := local_limit M u z hR l hl hzl c ((ball_subset_ball (min_le_left ..)).trans domc) (F q) (cf q) hql
  have Hm := local_limit M u z hR m hm hzm d ((ball_subset_ball (min_le_right ..)).trans domd) (F w) (cf w) hwm
  have hd := shrinking_integrals Ω z (d-z) (c-z) hR u
  dsimp only at hd
  have lim := Hl.sub Hm
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique lim
  simpa only [mul_sub] using hd

/-- A cell polynomial representing an H¹₀ value vanishes at every point of the
physical boundary lying in that closed cell, including isolated contact at a vertex. -/
theorem PlaneNVBMeshV2.cell_polynomial_eq_zero_at_boundary_point
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (u : SpatialH10 n₂ Ω) (t : PlaneNVBNode r) (ht : t ∈ M.val.leafNodes)
    (q : MvPolynomial (Fin 2) ℝ) (z : NVBPlane)
    (hq : (fun x => (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from u.value.val) x)
      =ᵐ[volume.restrict (a.nodeTriangle t).triangle.closedInterior]
        fun x => MvPolynomial.eval (fun j => x j) q)
    (hzt : z ∈ (a.nodeTriangle t).triangle.closedInterior) (hz : z ∈ frontier (Ω : Set NVBPlane)) :
    MvPolynomial.eval (fun j => z j) q = 0 := by
  obtain ⟨c,hc⟩ := (M.cell_interior_nonempty_subset_domain_internal t ht).1
  obtain ⟨Rc,hRc,dom⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  obtain ⟨d,Rd,hRd,ext⟩ := a.property.1.exists_exterior_balls hz
  let R := min Rc Rd
  have hR : 0<R := lt_min hRc hRd
  let F (x : NVBPlane) := MvPolynomial.eval (fun j => x j) q
  have cf : Continuous F := q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hi := local_limit M u z hR t ht hzt c
    (((ball_subset_ball (min_le_left ..)).trans dom).trans interior_subset) F cf hq
  have dh := shrinking_integrals Ω z d (c-z) hR u
  have ext_zero (n) : ballIntegral Ω (z+scale n • d) (scale n*R) u=0 := by
    rw [ballIntegral_eq,Measure.restrict_restrict measurableSet_ball]
    have hsub := (ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_right Rc Rd)
      (scale_pos n).le)).trans (ext (scale n) (scale_pos n) (scale_le_one n))
    have hempty : ball (z+scale n • d) (scale n*R) ∩ (Ω : Set NVBPlane) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => hsub hx.1 hx.2
    rw [hempty,Measure.restrict_empty,integral_zero_measure]
  dsimp only at dh
  simp_rw [ext_zero,sub_zero] at dh
  exact tendsto_nhds_unique hi dh

end SpaceTimeOptimality.Optimality
