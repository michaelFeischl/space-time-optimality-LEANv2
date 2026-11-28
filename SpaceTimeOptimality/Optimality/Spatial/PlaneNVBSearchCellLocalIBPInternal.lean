module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosureDirectionalInnerIBP
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Local integration by parts with a compact smooth test in a planar cell,
for both an actual Sobolev weak gradient and a bivariate polynomial. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem planeNVBSearchCellWeakIBP_internal (Ω : Opens NVBPlane)
    (u : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (U : Set NVBPlane) (hU : U⊆Ω)
    (φ : NVBPlane→ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆U)
    (i : Fin 2) :
    let V : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := u.value.val
    let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u
    (∫ y in U,V y*fderiv ℝ φ y (EuclideanSpace.single i 1))= -(∫ y in U,(G y) i*φ y) := by
  intro V G
  let n : {d : ℕ // 0<d} := ⟨2,Nat.zero_lt_succ 1⟩
  let v : NVBPlane := EuclideanSpace.single i 1
  let ψ : TestFunction Ω ℝ ⊤ := ⟨φ,hφ,hc,hs.trans hU⟩
  let μ := volume.restrict (Ω : Set NVBPlane)
  have hp := spatialSmoothGraphClosure_directional_inner_ibp n Ω u.value.val (SpatialH10.gradient n Ω u)
    ((SpatialH10.mem_graph_iff_eq_gradient n Ω u _).mpr rfl) ψ v
  let fd := fun y => fderiv ℝ φ y v
  have hdc : Continuous fd := (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hds : HasCompactSupport fd := (hc.fderiv ℝ).comp_left (g:=fun L : NVBPlane→L[ℝ]ℝ => L v) (by simp)
  let hd := hdc.memLp_of_hasCompactSupport hds (μ:=μ) (p:=2)
  let fs := fun y => φ y • v
  have hsc : Continuous fs := hφ.continuous.smul continuous_const
  have hfs : HasCompactSupport fs := hc.smul_right
  let hw := hsc.memLp_of_hasCompactSupport hfs (μ:=μ) (p:=2)
  have he₁ : spatialDirectionalTestL2 n Ω ψ v=hd.toLp fd := rfl
  have he₂ : spatialScaledTestVectorL2 n Ω ψ v=hw.toLp fs := rfl
  rw [he₁,he₂] at hp
  change (∫ y,inner ℝ (V y) ((hd.toLp fd) y) ∂μ)= -(∫ y,inner ℝ (G y) ((hw.toLp fs) y) ∂μ) at hp
  have hvv : (∫ y in (Ω : Set NVBPlane),V y*fd y)=∫ y in U,V y*fd y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hU
    intro y hy
    have hm : y∉tsupport φ := fun h => hy.2 (hs h)
    simp [fd,fderiv_of_notMem_tsupport ℝ hm]
  have hgg : (∫ y in (Ω : Set NVBPlane),(G y) i*φ y)=∫ y in U,(G y) i*φ y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hU
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hs h))]
  rw [← hvv,← hgg]
  calc
    _ = (∫ y,inner ℝ (V y) ((hd.toLp fd) y) ∂μ) := by
      apply integral_congr_ae
      filter_upwards [hd.coeFn_toLp] with y hy
      simp [hy,Real.inner_apply,mul_comm]
    _ = _ := hp
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hw.coeFn_toLp] with y hy
      simp [hy,fs,v,inner_smul_right,EuclideanSpace.inner_single_right,mul_comm]

theorem planeNVBSearchCellPolynomialIBP_internal (q : MvPolynomial (Fin 2) ℝ)
    (U : Set NVBPlane) (φ : NVBPlane→ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ⊆U) (i : Fin 2) :
    let P := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q
    let D := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i q)
    (∫ y in U,P y*fderiv ℝ φ y (EuclideanSpace.single i 1))= -(∫ y in U,D y*φ y) := by
  intro P D
  let v : NVBPlane := EuclideanSpace.single i 1
  let dφ := fun y => fderiv ℝ φ y v
  have pc : Continuous P := q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have dc : Continuous D := (MvPolynomial.pderiv i q).continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have fc : Continuous dφ := (hφ.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have fs : HasCompactSupport dφ := (hc.fderiv ℝ).comp_left (g:=fun L : NVBPlane→L[ℝ]ℝ => L v) (by simp)
  have hP (y : NVBPlane) : HasLineDerivAt ℝ P (D y) y v := by
    have h := planeNVBNormalPolynomial_hasDerivAt_internal v y q 0
    simpa [HasLineDerivAt,P,D,v,planeNVBNormalPolynomialInternal,EuclideanSpace.single,add_comm,mul_comm] using h
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ:=volume) (B:=ContinuousLinearMap.mul ℝ ℝ) (f:=P) (f':=D) (g:=φ) (g':=dφ) (v:=v)
    ((dc.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((pc.mul fc).integrable_of_hasCompactSupport fs.mul_left)
    ((pc.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun y _ => hP y) (fun y _ => (hφ.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt v)
  have hvv : (∫ y in U,P y*dφ y)=∫ y,P y*dφ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hm : y∉tsupport φ := fun h => hy (hs h)
    simp [dφ,fderiv_of_notMem_tsupport ℝ hm]
  have hgg : (∫ y in U,D y*φ y)=∫ y,D y*φ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))]
  exact hvv.trans (h.trans (congrArg Neg.neg hgg.symm))

end SpaceTimeOptimality.Optimality
