module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedEnergyLowerBound
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointOverlayInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRefinedLeafStatusInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalPivotKernelInternal

/-! The reduced mass projection of a planar trial derivative is controlled
by its discrete elliptic representative (Lemma 3.3, applied to the derivative). -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
  (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

private theorem projected_dual_pair (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (x y : V₂) :
    let S := M.localAmbientMassProjectorInternal p
    inner ℝ x.value.val (S y).value.val = inner ℝ (S x).value.val y.value.val := by
  intro S
  have h₁ := M.localMassProjector_pair_internal p x (M.massProjectorInternal p y)
  have h₂ := M.localMassProjector_pair_internal p y (M.massProjectorInternal p x)
  change inner ℝ (S y).value.val (S x).value.val = inner ℝ (S y).value.val x.value.val at h₁
  change inner ℝ (S x).value.val (S y).value.val = inner ℝ (S x).value.val y.value.val at h₂
  exact (real_inner_comm (S y).value.val x.value.val).trans
    (h₁.symm.trans ((real_inner_comm (S x).value.val (S y).value.val).trans h₂))

private theorem slab_comp_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F)
    (a b : ℝ) (hab : a < b) (A : PolynomialModule ℝ E) :
    ‖L.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab A)‖^2 =
      ∫ t in a..b, ‖L (PolynomialModule.eval t A)‖^2 := by
  let u := heatPolynomialModule_evalLp_Ioc_internal a b hab A
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp u, (heatPolynomialModule_eval_memLp_Ioc_internal A a b hab).coeFn_toLp]
    with t h₁ h₂
  change u t = PolynomialModule.eval t A at h₂
  rw [h₁,h₂,real_inner_self_eq_norm_sq]

/-- The elliptic test identity controls the reduced derivative in its full
dual norm. The spatial projector stability uses the source constant once;
the norming test is polynomial in time because the trial derivative is. -/
theorem PlaneNVBSpaceTimeMeshV2.reducedDerivative_energy_control
    (C : {c : ℝ // 0 < c}) (hC : Q.UsesMassProjectorStabilityInternal p C)
    (P : Q.trialStageInternal p k) (z : Q.radauOrdinaryTestSpaceInternal p k)
    (hz : ∀ v : Q.radauOrdinaryTestSpaceInternal p k, inner ℝ z.val v.val =
      heatTimeDualPairingInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2.val.2.val.2 v.val) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let M := planeNVBReducedSpatialInternal Q.time Q.spatial
    ∑ i, ‖(J.comp ((M i).localAmbientMassProjectorInternal p)).compLp
      (heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
        (heatPolynomialModuleDerivativeInternal (P.val i)))‖^2 ≤ C.val^2 * ‖z.val‖^2 := by
  intro J M
  let S i := (M i).localAmbientMassProjectorInternal p
  let D i := heatPolynomialModuleDerivativeInternal (P.val i)
  let A i := J.comp (S i)
  let R : SpatialH10Dual n₂ Ω →L[ℝ] V₂ :=
    (InnerProductSpace.toDual ℝ V₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B i := (S i).comp (R.comp (A i))
  let W i := PolynomialModule.map ℝ (B i).toLinearMap (D i)
  let val i t := PolynomialModule.eval t (D i)
  let out i t := PolynomialModule.eval t (W i)
  have out_eval i t : out i t = S i (R (A i (val i t))) :=
    PolynomialModule.eval_map ℝ (B i).toLinearMap (D i) t
  have hred i t : out i t ∈ planeNVBConformingFESubmoduleInternal p (M i) := by
    rw [out_eval]
    exact ((M i).massProjectorInternal p _).property
  have hactive i : planeNVBConformingFESubmoduleInternal p (M i) ≤
      planeNVBConformingFESubmoduleInternal p (Q.spatial i) := by
    have h := (M i).feSpace_subset_of_history_internal (Q.spatial i) p
      ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
        (Q.reduced_refines_adjacent_internal i i (.inl rfl)))
    rwa [← planeNVBConformingFESubmodule_coe_internal, ← planeNVBConformingFESubmodule_coe_internal] at h
  let ψ (i) : Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2)
      (fun l => planeNVBConformingFESubmoduleInternal p (Q.spatial l))
      (fun l => planeNVBConformingFESubmoduleInternal p (M l)) i :=
    ⟨W i, fun m hm => by
      change B i ((D i).coeff m) = 0
      rw [heatPolynomialModuleDerivative_coeff_eq_zero (P.val i) (k.val-2+1)
        (fun l hl => P.property.1 i l (by have := k.property; omega)) m hm, map_zero],
      fun t _ => hactive i (hred i t), hred i _⟩
  obtain ⟨v, hv⟩ := (Q.radauOrdinary_family_existsUnique_internal p k ψ).exists
  have hder := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.2.2
  let u i := heatPolynomialModule_evalLp_Ioc_internal _ _
    (Q.time.cut_strictMono i.castSucc_lt_succ) (D i)
  let e i := ‖(A i).compLp (u i)‖^2
  let := spatialH10DualRieszInnerInternal n₂ Ω
  have hE i : e i = ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
      ‖A i (val i t)‖^2 := slab_comp_norm_sq (A i) _ _ _ (D i)
  have pair i t : inner ℝ (val i t).value.val (out i t).value.val = ‖A i (val i t)‖^2 := by
    let d := A i (val i t)
    rw [out_eval, projected_dual_pair p (M i)]
    change inner ℝ (S i (val i t)).value.val (R d).value.val = ‖d‖^2
    rw [← spatialGelfandPivotCLMInternal_apply_apply]
    change (show V₂ →L[ℝ] ℝ from d) (R d) = ‖d‖^2
    rw [← show inner ℝ (R d) (R d) = (show V₂ →L[ℝ] ℝ from d) (R d)
      from InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
    exact congrArg (·^2) ((InnerProductSpace.toDual ℝ V₂).symm.norm_map d)
  have energy : ∑ i, e i = inner ℝ z.val v.val := by
    rw [hz]
    have h := Q.time.sum_slab_dual_of_ae_internal n₂ Ω
      (Q.trialStageAmbientInternal p k P).2.val.2.val.2 v.val _ out hder hv
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro i _
    rw [hE]
    apply intervalIntegral.integral_congr
    intro t _
    exact (pair i t).symm.trans (spatialGelfandPivotCLMInternal_apply_apply n₂ Ω _ _).symm
  have hS i (x : V₂) : ‖S i x‖ ≤ C.val * ‖x‖ := by
    have h := (hC i).2.2 x
    rw [(M i).fullMassProjector_energy_agree_internal p x] at h
    exact h
  have bound : ‖v.val‖^2 ≤ C.val^2 * ∑ i, e i := by
    rw [← Q.time.sum_slab_energy_of_ae_internal v.val out hv, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hE, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (Q.time.cut_strictMono i.castSucc_lt_succ).le
    · exact (heatTemporalPolynomial_eval_continuous_internal (W i)).norm.pow 2 |>.intervalIntegrable _ _
    · exact (continuous_const.mul (((A i).continuous.comp
        (heatTemporalPolynomial_eval_continuous_internal (D i))).norm.pow 2)).intervalIntegrable _ _
    intro t _
    rw [out_eval, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (hS i _).trans_eq (congrArg (C.val * ·) ((InnerProductSpace.toDual ℝ V₂).symm.norm_map _))
  change ∑ i, e i ≤ C.val^2 * ‖z.val‖^2
  have hnon : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb : ‖v.val‖ ≤ C.val * Real.sqrt (∑ i, e i) := by
    apply le_of_sq_le_sq _ (mul_nonneg C.property.le (Real.sqrt_nonneg _))
    rwa [mul_pow,Real.sq_sqrt hnon]
  have he := energy.le.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  have hs : Real.sqrt (∑ i, e i) ≤ C.val * ‖z.val‖ := by
    by_cases hzero : ∑ i, e i = 0
    · rw [hzero,Real.sqrt_zero]
      exact mul_nonneg C.property.le (norm_nonneg _)
    · have hpos := Real.sqrt_pos.mpr (lt_of_le_of_ne hnon (Ne.symm hzero))
      apply (le_of_mul_le_mul_right _ hpos : _ ≤ _)
      rw [← sq,Real.sq_sqrt hnon]
      linarith only [he]
  have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rwa [Real.sq_sqrt hnon,mul_pow] at hs2

/-- For every trial the representing ordinary test exists and controls the
reduced derivative. Only the standing spatial projector stability is assumed. -/
theorem PlaneNVBSpaceTimeMeshV2.exists_reducedDerivative_energy_control
    (C : {c : ℝ // 0 < c}) (hC : Q.UsesMassProjectorStabilityInternal p C)
    (P : Q.trialStageInternal p k) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let M := planeNVBReducedSpatialInternal Q.time Q.spatial
    ∃ z : Q.radauOrdinaryTestSpaceInternal p k,
      (∀ v : Q.radauOrdinaryTestSpaceInternal p k, inner ℝ z.val v.val =
        heatTimeDualPairingInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2.val.2.val.2 v.val) ∧
      ∑ i, ‖(J.comp ((M i).localAmbientMassProjectorInternal p)).compLp
        (heatPolynomialModule_evalLp_Ioc_internal _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
          (heatPolynomialModuleDerivativeInternal (P.val i)))‖^2 ≤ C.val^2 * ‖z.val‖^2 := by
  obtain ⟨z, _, hz, _, _, _⟩ := Q.exists_radau_energy_test p k P
  exact ⟨z, hz, Q.reducedDerivative_energy_control p k C hC P z hz⟩

end SpaceTimeOptimality.Optimality
