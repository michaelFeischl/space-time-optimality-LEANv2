module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalPairingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointCorrectionBoundInternal

/-! Uniform physical L² boundedness of the actual alternate Radau test in
a real Hilbert fiber, using the scaled outgoing interpolation correction. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A positive degree-only bound for the local and globally assembled adjoint tests. -/
noncomputable def heatRadauAdjointOperatorBoundInternal (j : ℕ) : ℝ :=
  1+(1+heatRadauAdjointEndpointBoundInternal ⟨j+2,by omega⟩) *
    (((j+1)+(j+1)).choose (j+1):ℝ)*Real.sqrt (2*((j+1:ℕ):ℝ)+1)

/-- Positivity of the uniform adjoint bound. -/
theorem heatRadauAdjointOperatorBoundInternal_pos (j : ℕ) : 0<heatRadauAdjointOperatorBoundInternal j := by
  have hΦ := heatRadauAdjointEndpointBoundInternal_pos ⟨j+2,by omega⟩
  unfold heatRadauAdjointOperatorBoundInternal
  positivity

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- L² bound for the actual adjoint, with the same explicit positive constant
for every physical interval, Hilbert fiber and mesh. -/
theorem TimePartition.radauAdjointLocal_L2_norm_le_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    ‖(P.radauAdjointLocal_memLp_internal i j ψ).toLp (P.radauAdjointLocalInternal i j ψ)‖ ≤
      heatRadauAdjointOperatorBoundInternal j *
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (P.cut_strictMono i.castSucc_lt_succ) ψ‖ := by
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
  let h := P.slabLength i
  have hh : 0<h := P.slabLength_pos i
  let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
  let κ : {m : ℕ // 2≤m} := ⟨j+2,by omega⟩
  let Φ := P.radauAdjointEndpointInternal i κ
  let q := R.endpointCardinalInternal
  let d := P.radauAdjointCorrectionInternal i j ψ
  let ξ := heatRadauAdjointEndpointBoundInternal κ
  have hξ : 0<ξ := heatRadauAdjointEndpointBoundInternal_pos κ
  let O := heatPolynomialModule_evalLp_Ioc_internal a b hab ψ
  let Q := q • PolynomialModule.single ℝ 0 d
  let U := heatPolynomialModule_evalLp_Ioc_internal a b hab Q
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let V := M.compLp (Φ.memLp.toLp Φ.value)
  let A := (P.radauAdjointLocal_memLp_internal i j ψ).toLp (P.radauAdjointLocalInternal i j ψ)
  have qEval (t : ℝ) : PolynomialModule.eval t Q=q.eval t • d := by
    simp only [Q,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul]
  have hQ : ‖U‖≤Real.sqrt h*‖d‖ := by
    have hq := R.endpointCardinal_integral_internal q (by exact R.endpointCardinal_characterization_internal.1.le)
    have last := R.endpointCardinal_characterization_internal.2 (Fin.last (j+1))
    have hb : R.node (Fin.last (j+1))=b := R.last_eq_right
    rw [hb,if_pos (by simp : (Fin.last (j+1)).val=j+2-1)] at last
    change q.eval b=1 at last
    rw [last,mul_one] at hq
    change (∫ t in a..b, q.eval t*q.eval t)=h/((j+2:ℕ):ℝ)^2 at hq
    have hsq : ‖U‖^2=(h/((j+2:ℕ):ℝ)^2)*‖d‖^2 := by
      rw [← real_inner_self_eq_norm_sq U,L2.inner_def,← hq,← intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_of_le hab.le]
      apply integral_congr_ae
      filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab).coeFn_toLp] with t ht
      change U t=PolynomialModule.eval t Q at ht
      rw [real_inner_self_eq_norm_sq,ht,qEval,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      ring
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [hsq,mul_pow,Real.sq_sqrt hh.le]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact div_le_self hh.le (by have hj := Nat.cast_nonneg (α:=ℝ) j; push_cast; nlinarith)
  have hV : ‖V‖≤ξ*(Real.sqrt h*‖d‖) := by
    have hM : ‖M‖=‖d‖ := by simp [M,ContinuousLinearMap.norm_smulRight_apply]
    calc
      _ ≤ ‖M‖ * ‖Φ.memLp.toLp Φ.value‖ := M.norm_compLp_le _
      _ ≤ ‖d‖*(ξ*Real.sqrt h) := by rw [hM]; exact mul_le_mul_of_nonneg_left Φ.norm_le (norm_nonneg _)
      _ = _ := by ring
  have he : A=O-U+V := by
    apply Lp.ext
    filter_upwards [(P.radauAdjointLocal_memLp_internal i j ψ).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal ψ a b hab).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal Q a b hab).coeFn_toLp,
      M.coeFn_compLp (Φ.memLp.toLp Φ.value),Φ.memLp.coeFn_toLp,Lp.coeFn_add (O-U) V,Lp.coeFn_sub O U]
      with t ha ho hu hv hΦ hAdd hSub
    change A t=P.radauAdjointLocalInternal i j ψ t at ha
    change O t=PolynomialModule.eval t ψ at ho
    change U t=PolynomialModule.eval t Q at hu
    change V t=(Φ.memLp.toLp Φ.value t) • d at hv
    change A t=(O-U+V) t
    change (O-U+V) t=(O-U) t+V t at hAdd
    change (O-U) t=O t-U t at hSub
    rw [ha,hAdd,hSub,ho,hu,hv,hΦ,qEval,P.radauAdjointLocal_decompose_internal i j ψ hψ t]
    change _=_+q.eval t • d-q.eval t • d+_
    rw [add_sub_cancel_right]
    rfl
  let c : ℝ := ((j+1)+(j+1)).choose (j+1)
  let z := Real.sqrt (2*((j+1:ℕ):ℝ)+1)
  have hd : Real.sqrt h*‖d‖≤c*z*‖O‖ := P.radauAdjointCorrection_scaled_le_internal i j ψ hψ
  change ‖A‖≤heatRadauAdjointOperatorBoundInternal j*‖O‖
  rw [he]
  calc
    _ ≤ ‖O‖+‖U‖+‖V‖ := (norm_add_le ..).trans (add_le_add (norm_sub_le O U) (le_refl ‖V‖))
    _ ≤ ‖O‖+(1+ξ)*(Real.sqrt h*‖d‖) := by linarith only [hQ,hV]
    _ ≤ ‖O‖+(1+ξ)*(c*z*‖O‖) := by gcongr
    _ = _ := by change _=(1+(1+ξ)*c*z)*‖O‖; ring

end SpaceTimeOptimality.Optimality
