module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10DualRieszInner
import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectFieldProjectionInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionSuccessorOscillationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauProjectedLoadOscillation
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphResidualBoundInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedFullGalerkinInternal

/-! Equivalence of the physical heat residual and the graph error for the planar
selected solve, the starting point of the two bounds in the Radau companion paper, Theorem 4.2. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- With resolved initial data, the norm of the unprojected residual controls
the whole error in the source graph norm and is bounded by twice that error.
Both estimates hold uniformly for the actual physical data and the selected
Radau solution. -/
theorem PlaneNVBSpaceTimeMeshV2.originalResidual_error_bounds
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let n := (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
    let u := heatActualSolutionInternal n Ω T x f
    let v := planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f
    let res := (spatialGelfandPivotCLMInternal n Ω).compLp f -
      ((show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from v.val.2.val.2)+(heatVariationalLaplacianInternal n Ω).compLp v.val.1)
    let e := heatAmbientGraphPointInternal n Ω T u - heatAmbientGraphPointInternal n Ω T v
    ‖e‖ ≤ ‖res‖ ∧ ‖res‖ ≤ 2*‖e‖ := by
  intro n u v res e
  let B := heatAmbientGraphBilinearInternal n Ω T
  let R := heatTimeRieszInverseInternal n Ω T
  have sameTrace : (heatAmbientGraphPointInternal n Ω T u).snd = (heatAmbientGraphPointInternal n Ω T v).snd :=
    (heatActualSolution_spec_internal n Ω T x f).1.trans
      (planeNVBSelectedAmbient_initialTrace_internal Q.time Q.spatial j p x hx f).symm
  have he : B e = innerSL ℝ (R res) := by
    ext test
    change (B (heatAmbientGraphPointInternal n Ω T u - heatAmbientGraphPointInternal n Ω T v)) test = _
    rw [map_sub,ContinuousLinearMap.sub_apply]
    change _ = inner ℝ (R res) test
    rw [heatTimeRieszInverse_pair_internal]
    rw [show res = (spatialGelfandPivotCLMInternal n Ω).compLp f -
      ((show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from v.val.2.val.2)+(heatVariationalLaplacianInternal n Ω).compLp v.val.1) from rfl,
      ← heatTimeRieszInverse_pair_internal,map_sub,inner_sub_left,
      heatTimeRieszInverse_pair_internal,heatTimeRieszInverse_pair_internal]
    exact congrArg₂ (·-·) ((heatActualSolution_spec_internal n Ω T x f).2 test)
      (heatAmbientGraph_functional_pair_internal n Ω T v test)
  have normEq : ‖B e‖ = ‖res‖ := by
    rw [he,innerSL_apply_norm,heatTimeRieszInverse_norm_eq_internal]
  exact ⟨(heatAmbientGraph_norm_sub_le_residual_internal n Ω T u v sameTrace).trans_eq normEq,
    normEq ▸ heatAmbientGraphBilinear_norm_le_internal n Ω T e⟩

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- On one physical slab the temporal estimator is efficient for any
degree-bounded trial. The derivative contributes no degree-k coefficient to
its heat operator, and the spatial variational Laplacian preserves the norm
of the remaining coefficient. -/
theorem TimePartition.temporalIndicatorSq_le_residual_add_oscillation
    {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (P : PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω))
    (hp : ∀ m, j+2<m → P.coeff m=0)
    (f g : Lp (SpatialH10Dual ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))))
    :
    letI := spatialH10DualRieszInnerInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    letI : CompleteSpace (SpatialH10Dual ⟨2,Nat.zero_lt_succ 1⟩ Ω) := by unfold SpatialH10Dual; infer_instance
    HasSlabLoadDerivativeInternal (fun t => f t) (I.cut i.castSucc) (I.cut i.succ) g →
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let A := heatVariationalLaplacianInternal n₂ Ω
    let W := PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal P) +
      PolynomialModule.map ℝ A.toLinearMap P
    let Wlp := (heatTemporalPolynomial_eval_memLp_internal W (I.cut i.castSucc) (I.cut i.succ)).toLp
      (fun t => PolynomialModule.eval t W)
    let osc := heatSlabDataOscillationInternal j _ _ (I.cut_strictMono i.castSucc_lt_succ) g
    ‖I.radauPolynomialDefectLpInternal i j P‖^2 + osc ≤ 9*(‖f-Wlp‖^2+osc) := by
  letI := spatialH10DualRieszInnerInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  letI : CompleteSpace (SpatialH10Dual ⟨2,Nat.zero_lt_succ 1⟩ Ω) := by unfold SpatialH10Dual; infer_instance
  intro hf J A W Wlp osc
  have low (m) (hm : j+1<m) := heatPolynomialModuleDerivative_coeff_eq_zero P (j+1) hp m hm
  have high (m : ℕ) (hm : j+1<m) : W.coeff m = A (P.coeff m) := by
    change J ((heatPolynomialModuleDerivativeInternal P).coeff m) + A (P.coeff m) = _
    rw [low m hm,map_zero,zero_add]
  have normDef : ‖I.radauPolynomialDefectLpInternal i j W‖ = ‖I.radauPolynomialDefectLpInternal i j P‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine (I.radauPolynomialDefectLpInternal_norm_sq i j W).trans
      (Eq.trans ?_ (I.radauPolynomialDefectLpInternal_norm_sq i j P).symm)
    rw [high _ (by omega)]
    exact congrArg (fun t : ℝ => _ * t^2) (heatVariationalLaplacian_norm_eq_internal n₂ Ω _)
  have bound := I.radauDefect_le_field_projection_residual_internal i j W
    (fun m hm => (high m (by omega)).trans (by rw [hp m hm,map_zero])) f
  dsimp only at bound
  have boundP := normDef.symm.le.trans bound
  change _ ≤ _*(‖Wlp-f‖+_) at boundP
  rw [norm_sub_rev Wlp f] at boundP
  let fLow := heatHilbertSlabPolynomialProjection_internal (j+1) (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ) f
  have approximation : ‖f-fLow‖^2 ≤ osc :=
    heatLoadProjection_successor_sq_le_oscillation_internal j _ _ (I.cut_strictMono i.castSucc_lt_succ) f g hf
  have hden : 0 < 2*(j+2 : ℝ)-1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have factor : Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨zero_le_two,(div_le_iff₀ hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩
  have h : ‖I.radauPolynomialDefectLpInternal i j P‖ ≤ 2*(‖f-Wlp‖+‖f-fLow‖) :=
    boundP.trans (mul_le_mul_of_nonneg_right factor (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have square := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [square,approximation,sq_nonneg (‖f-Wlp‖-‖f-fLow‖),sq_nonneg ‖f-Wlp‖]

end SpaceTimeOptimality.Optimality
