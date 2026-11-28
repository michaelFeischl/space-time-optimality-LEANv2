module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedPhysicalCoordinatesInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageDifferenceEnergyInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointConsistencyInternal

/-! Polynomial-adjoint consistency and the planar implication from the augmented
inf-sup estimate to quasi-best approximation in the Radau companion paper, §3. -/

public section
open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V" => SpatialH10 n₂ Ω
local notation "H" => SpatialL2 n₂ Ω
local notation "μ" => volume.restrict (Ioo (0 : ℝ) T.val)

variable (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
  (p : {q : ℕ // 1 ≤ q}) (j : ℕ)
local notation "k" => (Subtype.mk (j+2) (Nat.le_add_left 2 j) : {q : ℕ // 2 ≤ q})

/-- The slabwise polynomial adjoint represents the ordinary Radau form on every trial. -/
theorem planeNVB_polynomialAdjoint_form
    (P : Q.trialStageInternal p k) (z : Q.radauOrdinaryTestSpaceInternal p k)
    (v : Lp V 2 μ)
    (hv : ∀ i, ⇑v =ᵐ[volume.restrict (Q.time.slab i)]
      ⇑(Q.time.radauPolynomialAdjointInternal i j ((Q.radauOrdinaryFamilyEquivInternal p k z i).val))) :
    planeNVBOrdinaryRadauResidualInternal Q p k P (Q.radauOrdinaryFamilyEquivInternal p k z) =
      heatAmbientGraphBilinearInternal n₂ Ω T
        (heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2) v := by
  let ψ := Q.radauOrdinaryFamilyEquivInternal p k z
  let g i := ⇑(Q.time.radauPolynomialAdjointInternal i j (ψ i).val)
  let X := (Q.trialStageAmbientInternal p k P).2
  let J := spatialH10ValueContinuousInternal n₂ Ω
  let Id := ContinuousLinearMap.id ℝ V
  let G := spatialGelfandPivotCLMInternal n₂ Ω
  let du : Lp (SpatialH10Dual n₂ Ω) 2 μ := X.val.2.val.2
  have hd := Q.time.sum_slab_dual_of_ae_internal n₂ Ω du v _ g
    (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.2.2 hv
  let field : Lp V 2 μ := X.val.1
  have hs := Q.time.sum_slab_inner_of_ae_internal field v _ g
    (Q.trialStageAmbient_value_slab_internal p k P) hv
  change _ = inner ℝ (heatTimeRieszInverseInternal n₂ Ω T du + field) v
  rw [inner_add_left, heatTimeRieszInverse_pair_internal n₂ Ω T du v, ← hd, ← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let D := heatPolynomialModuleDerivativeInternal (P.val i)
  have hD := heatPolynomialModuleDerivative_coeff_eq_zero (P.val i) (j+1) (P.property.1 i)
  have hz : ∀ m, j+1<m → (ψ i).val.coeff m=0 := (ψ i).property.1
  have der := Q.time.radauPolynomialAdjoint_integral_internal i j J J D (ψ i).val
    (fun m hm => hD m (by omega)) hz
  dsimp only at der
  rw [Q.time.radauInterpolantPolynomial_fixed_low_internal i j D hD] at der
  have stiff := Q.time.radauPolynomialAdjoint_integral_internal i j Id Id
    (P.val i) (ψ i).val (P.property.1 i) hz
  have pivot (b c : V) : (show V →L[ℝ] ℝ from G (J b)) c = inner ℝ (J b) (J c) :=
    spatialGelfandPivotCLMInternal_apply_apply n₂ Ω _ _
  change _ = (∫ t in _.._, (show V →L[ℝ] ℝ from G (J (PolynomialModule.eval t D))) (g i t)) + _
  simp_rw [pivot]
  exact congrArg₂ (· + ·) der stiff

private theorem selected_moment (x : V)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp H 2 μ) (z : Q.radauOrdinaryTestSpaceInternal p k) :
    let ψ := Q.radauOrdinaryFamilyEquivInternal p k z
    let S : Q.trialStageInternal p k := ⟨_,Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let F i := (heatTemporalProjectLoadOnSlab n₂ Ω T Q.time (j+2) f i).val
    planeNVBOrdinaryRadauResidualInternal Q p k S ψ =
      ∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
        inner ℝ (PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i j (F i)).val)
          (PolynomialModule.eval t (ψ i).val).value.val := by
  intro ψ S F
  apply Finset.sum_congr rfl
  intro i _
  let J := spatialH10ValueContinuousInternal n₂ Ω
  have hS := ((planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial j p x hx f).choose_spec.1.choose_spec.2 i).1
  have hz := (ψ i).property
  have hD := heatPolynomialModuleDerivative_coeff_eq_zero (S.val i) (j+1) (S.property.1 i)
  have mom := heatPhysicalProjectedSlab_alternateMoment_internal n₂ Ω Q.time i j _ _ _ f
    (S.val i) hS (ψ i).val hz.1 hz.2.1 hz.2.2
  exact (Q.time.radauAdjointLocal_heatResidual_eq_internal i j J _ (S.val i) (ψ i).val hD
    (S.property.1 i) hz.1).trans (mom.trans
      (Q.time.radauAdjointLocal_integral_internal i j (ContinuousLinearMap.id ℝ H) J (F i) (ψ i).val
        (heatTemporalProjectLoadOnSlab n₂ Ω T Q.time (j+2) f i).property hz.1).symm)

/-- On zero-trace trials the augmented inf-sup estimate uses only the ordinary test supremum. -/
theorem planeNVB_bound_homogeneous_trial
    (γ b : ℝ) (hb : 0 ≤ b) (stable : PlaneNVBAugmentedRadauInfSupInternal Q p k γ)
    (e : Q.trialStageInternal p k)
    (hzero : let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
      PolynomialModule.eval (Q.time.cut i.castSucc) (e.val i)=0)
    (bound : ∀ z : Q.radauOrdinaryTestSpaceInternal p k, ‖z.val‖≤1 →
      |planeNVBOrdinaryRadauResidualInternal Q p k e (Q.radauOrdinaryFamilyEquivInternal p k z)|≤b) :
    γ * ‖heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k e).2‖ ≤ b := by
  have est := stable e
  dsimp only at est
  rw [hzero,norm_zero,mul_zero,add_zero] at est
  apply est.trans
  apply csSup_le (Set.insert_nonempty ..)
  intro q hq
  rcases hq with zero | ⟨s,z,hsz,rfl⟩
  · exact zero ▸ hb
  · rw [Q.trialStageAmbient_initialTrace_internal p k e,hzero]
    change |inner ℝ (0 : H) s.val.value.val + _| ≤ b
    rw [inner_zero_left,zero_add]
    apply bound
    nlinarith [sq_nonneg ‖s.val.value.val‖,norm_nonneg z.val]

private theorem polynomialAdjoint_consistency (x : V)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp H 2 μ) (z : Q.radauOrdinaryTestSpaceInternal p k) :
    let S : Q.trialStageInternal p k := ⟨_,Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let B := heatAmbientGraphBilinearInternal n₂ Ω T
    let point (P : Q.trialStageInternal p k) :=
      heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2
    ∃ v : Lp V 2 μ, ‖v‖ ≤ heatRadauAdjointOperatorBoundInternal j*‖z.val‖ ∧
      (∀ P, planeNVBOrdinaryRadauResidualInternal Q p k P (Q.radauOrdinaryFamilyEquivInternal p k z)
        = B (point P) v) ∧
      B (point S) v = B (heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)) v := by
  intro S B point
  let ψ := Q.radauOrdinaryFamilyEquivInternal p k z
  obtain ⟨v,hv,hn,hLoad⟩ := Q.time.radauPolynomialAdjoint_modelLoad_global_internal j n₂ Ω z.val
    (fun i => (ψ i).val) (fun i => (ψ i).property.1)
    (fun i => (Q.radauOrdinary_polynomial_existsUnique_internal p k z i).choose_spec.1)
  refine ⟨v,hn,fun P => planeNVB_polynomialAdjoint_form Q p j P z v hv,?_⟩
  exact (planeNVB_polynomialAdjoint_form Q p j S z v hv).symm.trans
    ((selected_moment Q p j x hx f z).trans ((hLoad f).trans
      ((heatRadauPolynomialAdjoint_trueLoadPair_internal n₂ Ω T f v).symm.trans
        ((heatActualSolution_spec_internal n₂ Ω T x f).2 v).symm)))

private theorem quasiBestAt_of_augmented
    (γ : {c : ℝ // 0<c}) (stable : PlaneNVBAugmentedRadauInfSupInternal Q p k γ.val)
    (x : V) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp H 2 μ) (w : Q.trialStageInternal p k)
    (hw : (heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k w).2).snd=x.value.val) :
    let U := heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)
    ‖U-planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ ≤
      (1+2*heatRadauAdjointOperatorBoundInternal j/γ.val) *
        ‖U-heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k w).2‖ := by
  intro U
  let C := heatRadauAdjointOperatorBoundInternal j
  have hC : 0<C := heatRadauAdjointOperatorBoundInternal_pos j
  let point (v : Q.trialStageInternal p k) :=
    heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k v).2
  let S : Q.trialStageInternal p k := ⟨_,Q.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
  let B := heatAmbientGraphBilinearInternal n₂ Ω T
  let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
  let e := S-w
  have hS : point S=planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f :=
    congrArg (heatAmbientGraphPointInternal n₂ Ω T)
      (planeNVB_selected_trial_eq_cited_ambient_internal Q p j x hx f)
  have hsTrace : (point S).snd=x.value.val := by
    rw [hS]
    exact planeNVBSelectedAmbient_initialTrace_internal Q.time Q.spatial j p x hx f
  have hsub : point e=point S-point w := Q.trialStageAmbient_graphPoint_sub_internal p k S w
  have traceZero : (point e).snd=0 := by
    rw [hsub]
    change (point S).snd-(point w).snd=0
    exact sub_eq_zero.mpr (hsTrace.trans hw.symm)
  have initialZero : PolynomialModule.eval (Q.time.cut i.castSucc) (e.val i)=0 := by
    apply spatialH10ValueContinuousInternal_injective n₂ Ω
    rw [map_zero,spatialH10ValueContinuousInternal_apply]
    exact (Q.trialStageAmbient_initialTrace_internal p k e).symm.trans traceZero
  let b := 2*C*‖U-point w‖
  have hb : 0≤b := mul_nonneg (mul_nonneg zero_le_two hC.le) (norm_nonneg _)
  have bound : γ.val*‖point e‖≤b := by
    apply planeNVB_bound_homogeneous_trial Q p j γ.val b hb stable e initialZero
    intro z hz
    let ψ := Q.radauOrdinaryFamilyEquivInternal p k z
    obtain ⟨v,hn,forms,consistent⟩ := polynomialAdjoint_consistency Q p j x hx f z
    have hform : planeNVBOrdinaryRadauResidualInternal Q p k e ψ = B (U-point w) v := by
      rw [forms e]
      change B (point e) v = _
      rw [hsub,map_sub,map_sub]
      change B (point S) v - B (point w) v = B U v - B (point w) v
      exact congrArg (fun t => t-B (point w) v) consistent
    rw [hform,← Real.norm_eq_abs]
    have hvc : ‖v‖≤C := hn.trans ((mul_le_mul_of_nonneg_left hz hC.le).trans_eq (mul_one C))
    calc
      _ ≤ ‖B (U-point w)‖*‖v‖ := (B (U-point w)).le_opNorm v
      _ ≤ (2*‖U-point w‖)*C := mul_le_mul
        (heatAmbientGraphBilinear_norm_le_internal n₂ Ω T _) hvc (norm_nonneg _) (by positivity)
      _ = b := by dsimp [b]; ring
  have diff : ‖point S-point w‖ ≤ (2*C/γ.val)*‖U-point w‖ := by
    rw [←hsub,div_mul_eq_mul_div,le_div_iff₀ γ.property,mul_comm _ γ.val]
    exact bound
  change ‖U-planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ ≤
    (1+2*C/γ.val)*‖U-point w‖
  rw [←hS]
  calc
    _ = ‖(U-point w)-(point S-point w)‖ := congrArg norm (by abel)
    _ ≤ ‖U-point w‖+‖point S-point w‖ := norm_sub_le ..
    _ ≤ ‖U-point w‖+(2*C/γ.val)*‖U-point w‖ := add_le_add le_rfl diff
    _ = _ := by ring

/-- Theorem 3.5 supplies the single mesh-uniform constant needed by the
planar comparison estimate of Theorem 3.8 for the original heat forcing. -/
theorem planeNVB_uniform_quasiBest_of_augmented
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (augmented : PlaneNVBCitedUniformAugmentedInternal (a:=a) p k Cs Cg Cr) :
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p k Cs Cg Cr := by
  obtain ⟨γ, stable⟩ := augmented
  refine ⟨⟨_,add_pos zero_lt_one (div_pos
    (mul_pos zero_lt_two (heatRadauAdjointOperatorBoundInternal_pos j)) γ.property)⟩,?_⟩
  intro T base mesh sites x hx f w hw
  exact quasiBestAt_of_augmented mesh.val p j γ (stable mesh.val mesh.property.2 sites) x hx f w hw

end SpaceTimeOptimality.Optimality
