module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBOriginalResidualError
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalIndicatorValue
import SpaceTimeOptimality.Optimality.Analytic.OneDimProjectedDataEndpointInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalBoundedTemporalCompatibilityInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal

/-! Efficiency of the physical temporal indicator on the whole planar partition. -/

public section
open MeasureTheory Set TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
variable {Ω : Opens NVBPlane} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

theorem heatPhysicalSourceGradientDefect_norm_sq {T : {t : ℝ // 0<t}} (I : TimePartition T)
    (j : ℕ) (i : Fin I.slabCount)
    (P : {q : PolynomialModule ℝ (SpatialH10 n₂ Ω) // ∀ m, j+2<m → q.coeff m=0}) :
    ‖heatPhysicalSourceGradientDefectInternal n₂ Ω I j i P‖^2 =
      ‖I.radauPolynomialDefectLpInternal i j P.val‖^2 := by
  rw [heatPhysicalSourceGradientDefect_eq_algebraic_internal,heatPhysicalGradientDefectInternal,
    I.radauPolynomialDefectLpInternal_norm_sq,I.radauPolynomialDefectLpInternal_norm_sq]
  change _ * ‖spatialH10GradientLinear n₂ Ω (P.val.coeff (j+2))‖^2 = _
  rw [spatialH10GradientLinear_apply,spatialH10_norm_eq_gradientNorm]
  rfl

/-- On the open slab the actual time derivative plus the variational
Laplacian is precisely the evaluated polynomial heat operator. -/
theorem PlaneNVBSpaceTimeMeshV2.slabHeatOperator_eq
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {d : ℕ // 1≤d})
    (k : {d : ℕ // 2≤d}) (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount) :
    let v := (Q.trialStageAmbientInternal p k P).2
    let A := heatVariationalLaplacianInternal n₂ Ω
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    let D : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := v.val.2.val.2
    let op := D+A.compLp v.val.1
    let Z := PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal (P.val i))+
      PolynomialModule.map ℝ A.toLinearMap (P.val i)
    Q.time.overlayOpenRestrictInternal i op =
      (heatTemporalPolynomial_eval_memLp_internal Z (Q.time.cut i.castSucc) (Q.time.cut i.succ)).toLp
        (fun t => PolynomialModule.eval t Z) := by
  intro v A J D op Z
  let μ := volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))
  let restriction := Q.time.overlayOpenRestrictInternal (E:=SpatialH10Dual n₂ Ω) i
  have hμ := heatTimeSlabMeasure_le_global_internal T Q.time i
  have slab : μ ≤ volume.restrict (Q.time.slab i) := restrict_Ioo_eq_restrict_Ioc.le
  have restrictAE (u : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
      ⇑(restriction u) =ᵐ[μ] ⇑u := MemLp.coeFn_toLp ((Lp.memLp u).mono_measure hμ)
  apply Lp.ext
  have der := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.2.2 i
  have val := Q.trialStageAmbient_value_slab_internal p k P i
  filter_upwards [restrictAE op,(Lp.coeFn_add D (A.compLp v.val.1)).filter_mono (ae_mono hμ),
    (A.coeFn_compLp v.val.1).filter_mono (ae_mono hμ),
    der.filter_mono (ae_mono slab),val.filter_mono (ae_mono slab),
    (heatTemporalPolynomial_eval_memLp_internal Z (Q.time.cut i.castSucc) (Q.time.cut i.succ)).coeFn_toLp]
    with t hr hadd hl hd hv he
  refine hr.trans (hadd.trans ((congrArg₂ (·+·) hd (hl.trans (congrArg A hv))).trans ?_))
  rw [he]
  dsimp only [Z]
  rw [map_add (PolynomialModule.eval t)]
  exact congrArg₂ (·+·)
    (PolynomialModule.eval_map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal (P.val i)) t).symm
    (PolynomialModule.eval_map ℝ A.toLinearMap (P.val i) t).symm

/-- The actual temporal indicator of every full trial stage is controlled
by its unprojected heat residual and the derivative oscillation of its
original data. Both terms are pooled over the complete physical partition. -/
theorem PlaneNVBSpaceTimeMeshV2.temporalIndicatorSq_le_originalResidual
    {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {d : ℕ // 1≤d}) (j : ℕ)
    (P : Q.trialStageInternal p ⟨j+2,Nat.le_add_left 2 j⟩)
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₂ Ω T Q.time f) :
    letI := spatialH10DualRieszInnerInternal n₂ Ω
    letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let W (i : Fin Q.time.slabCount) := (⟨P.val i,
      ((Q.mem_trialStageInternal_iff p k P.val).1 P.property).1 i⟩ :
      {q : PolynomialModule ℝ (SpatialH10 n₂ Ω) // ∀ m,j+2<m → q.coeff m=0})
    let v := (Q.trialStageAmbientInternal p k P).2
    let pivot := spatialGelfandPivotCLMInternal n₂ Ω
    let res := pivot.compLp f -
      ((show Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from v.val.2.val.2)+
        (heatVariationalLaplacianInternal n₂ Ω).compLp v.val.1)
    ∃ g : (i : Fin Q.time.slabCount) → Lp (SpatialH10Dual n₂ Ω) 2
        (volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))),
      (∀ i, HasSlabLoadDerivativeInternal (fun t => pivot (f t)) (Q.time.cut i.castSucc) (Q.time.cut i.succ) (g i)) ∧
      (∑ i,(heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω Q.time j i (W i) f hf).val) ≤
        9*(‖res‖^2 + ∑ i,heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i)) := by
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro k W v pivot res
  let A := heatVariationalLaplacianInternal n₂ Ω
  let J := pivot.comp (spatialH10ValueContinuousInternal n₂ Ω)
  let D : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := v.val.2.val.2
  let F := pivot.compLp f
  let op := D+A.compLp v.val.1
  let spec i := (heatPhysicalSourceTemporalIndicatorSq_existsUnique n₂ Ω Q.time j i (W i) f hf).choose_spec.1
  let g i := (spec i).choose
  refine ⟨g,fun i => (spec i).choose_spec.1,?_⟩
  rw [Q.time.norm_sq_sum_open_restrictions_internal,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let μ := volume.restrict (Ioo (Q.time.cut i.castSucc) (Q.time.cut i.succ))
  let Z := PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal (P.val i))+
    PolynomialModule.map ℝ A.toLinearMap (P.val i)
  let ev := (heatTemporalPolynomial_eval_memLp_internal Z (Q.time.cut i.castSucc) (Q.time.cut i.succ)).toLp
    (fun t => PolynomialModule.eval t Z)
  let restriction := Q.time.overlayOpenRestrictInternal (E:=SpatialH10Dual n₂ Ω) i
  have hμ := heatTimeSlabMeasure_le_global_internal T Q.time i
  have slab : μ ≤ volume.restrict (Q.time.slab i) := restrict_Ioo_eq_restrict_Ioc.le
  have restrictAE (u : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
      ⇑(restriction u) =ᵐ[μ] ⇑u := MemLp.coeFn_toLp ((Lp.memLp u).mono_measure hμ)
  have eqOp : restriction op = ev := Q.slabHeatOperator_eq p k P i
  have eqRes : Q.time.overlayOpenRestrictInternal i res = restriction F-ev := by
    change Q.time.overlayOpenRestrictInternal i (F-op) = _
    rw [Q.time.overlayOpenRestrict_sub_internal,← eqOp]
  obtain ⟨u,hu,he,inc⟩ := (spec i).choose_spec.1
  have der : HasSlabLoadDerivativeInternal (restriction F) (Q.time.cut i.castSucc) (Q.time.cut i.succ) (g i) :=
    ⟨u,hu,he.trans (((restrictAE F).trans ((pivot.coeFn_compLp f).filter_mono (ae_mono hμ))).symm),inc⟩
  have hb := Q.time.temporalIndicatorSq_le_residual_add_oscillation i j (P.val i) (W i).property
    (restriction F) (g i) der
  let osc := heatSlabDataOscillationInternal j _ _ (Q.time.cut_strictMono i.castSucc_lt_succ) (g i)
  have aeq := congrArg (fun z : ℝ => z+osc) (heatPhysicalSourceGradientDefect_norm_sq Q.time j i (W i))
  have beq := congrArg (fun z : Lp (SpatialH10Dual n₂ Ω) 2 μ => 9*(‖z‖^2+osc)) eqRes.symm
  exact (spec i).choose_spec.2.le.trans (aeq.le.trans (hb.trans_eq beq))

end SpaceTimeOptimality.Optimality
