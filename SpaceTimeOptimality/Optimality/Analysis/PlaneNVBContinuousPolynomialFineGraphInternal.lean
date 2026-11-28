module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialTransferAmbientCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedTimeTrialMembershipInternal

/-! Realization and exact graph distance for matched physical polynomials
with the same prescribed initial value as the canonical fine solve. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- The degree and physical endpoint outputs of the temporal construction
produce an actual continuous ambient field. Its graph distance from the
original canonical fine field is exactly the two broken squared L² errors. -/
theorem planeNVB_continuousPolynomial_fineGraph_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (x : SpatialH10 n₂ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (A : TimePartition T) (W : Fin A.slabCount → PolynomialModule ℝ (SpatialH10 n₂ Ω))
    (hdegree : ∀ i m, k.val < m → (W i).coeff m = 0)
    (hjoin : ∀ i l, i.succ = l.castSucc →
      PolynomialModule.eval (A.cut i.succ) (W i) =
        PolynomialModule.eval (A.cut l.castSucc) (W l))
    (hinitial : PolynomialModule.eval 0 (W ⟨0,A.slabCount_pos⟩) = x) :
    let j := k.val-2
    let k' : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
    let poly := (planeNVB_projectedTime_existsUnique_internal F.time F.spatial j p x hx f).choose
    let trial : F.trialStageInternal p k' :=
      ⟨poly,F.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let fine := (F.trialStageAmbientInternal p k' trial).2
    let v : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := fine.val.1
    let dv : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := fine.val.2.val.2
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
    ∃ w : C(Icc (0 : ℝ) T.val,SpatialH10 n₂ Ω),
    ∃ X : HeatAmbientXFTCIntersection n₂ Ω T,
      w ⟨0,le_rfl,T.property.le⟩ = x ∧
      (∀ i t, t ∈ Icc (A.cut i.castSucc) (A.cut i.succ) →
        ∀ ht : t ∈ Icc 0 T.val, w ⟨t,ht⟩ = PolynomialModule.eval t (W i)) ∧
      (⇑(show Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.1)
        =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => w (projIcc 0 T.val T.property.le t)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (A.slab i),
        (show Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.2.val.2) t =
          J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))) ∧
      ‖heatAmbientGraphPointInternal n₂ Ω T X-heatAmbientGraphPointInternal n₂ Ω T fine‖^2 =
        ∑ i : Fin A.slabCount,
          ((∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖PolynomialModule.eval t (W i)-v t‖^2) +
           ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
             ‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))-dv t‖^2) := by
  classical
  intro j k' poly trial fine v dv J
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  letI : InnerProductSpace ℝ (SpatialH10Dual n₂ Ω) := spatialH10DualRieszInnerInternal _ _
  let pieces (i : Fin A.slabCount) :
      C(Icc (A.cut i.castSucc) (A.cut i.succ),SpatialH10 n₂ Ω) :=
    ⟨fun t => PolynomialModule.eval t.val (W i),
      (heatTemporalPolynomial_eval_continuous_internal (W i)).comp continuous_subtype_val⟩
  obtain ⟨w,hw,_⟩ := A.existsUnique_continuousMap_of_closedSlab_agree pieces
    (fun i l hil _ _ => hjoin i l hil)
  have hpol (i t) (ht : t ∈ Icc (A.cut i.castSucc) (A.cut i.succ))
      (hT : t ∈ Icc 0 T.val) : w ⟨t,hT⟩ = PolynomialModule.eval t (W i) :=
    hw i t ht hT
  have hcut (i : Fin (A.slabCount+1)) : A.cut i ∈ Icc (0 : ℝ) T.val :=
    ⟨by rw [← A.cut_zero]; exact A.cut_strictMono.monotone (Fin.zero_le _),
     by rw [← A.cut_last]; exact A.cut_strictMono.monotone (Fin.le_last _)⟩
  let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
  have hzero : A.cut first.castSucc = 0 := A.cut_zero
  have hwzero : w ⟨0,le_rfl,T.property.le⟩ = x :=
    (hpol first 0 ⟨hzero.le,(hcut first.succ).1⟩ ⟨le_rfl,T.property.le⟩).trans hinitial
  obtain ⟨X,hX,hDX,_⟩ := planeNVBSpatialTransfer_ambientCoordinates_internal A w W hpol
  refine ⟨w,X,hwzero,hpol,hX,hDX,?_⟩
  have htraceX := heatAmbient_trace_of_continuous_value_internal n₂ Ω T X w hX
  rw [hwzero] at htraceX
  have htraceFine := F.trialStageAmbient_initialTrace_internal p k' trial
  let firstF : Fin F.time.slabCount := ⟨0,F.time.slabCount_pos⟩
  have hsolve := (planeNVB_projectedTime_existsUnique_internal F.time F.spatial j p x hx f).choose_spec.1
  have hfirst : PolynomialModule.eval (F.time.cut firstF.castSucc) (poly firstF) = x := by
    exact (hsolve.choose_spec.2 firstF).1.2.1.trans hsolve.choose_spec.1
  change heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
    (heatAmbientAsWeakGraphInternal n₂ Ω T fine) =
    (PolynomialModule.eval (F.time.cut firstF.castSucc) (poly firstF)).value.val at htraceFine
  rw [hfirst] at htraceFine
  let z : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := X.val.1
  let dz : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := X.val.2.val.2
  have hμ (i : Fin A.slabCount) : volume.restrict (A.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T A i]
    exact heatTimeSlabMeasure_le_global_internal T A i
  have hz (i : Fin A.slabCount) : ⇑(z-v) =ᵐ[volume.restrict (A.slab i)]
      fun t => PolynomialModule.eval t (W i)-v t := by
    filter_upwards [hX.filter_mono (ae_mono (hμ i)),
      (Lp.coeFn_sub z v).filter_mono (ae_mono (hμ i)),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht he hm
    have htT : t ∈ Icc 0 T.val := ⟨(hcut i.castSucc).1.trans hm.1.le,hm.2.trans (hcut i.succ).2⟩
    have hv : z t = PolynomialModule.eval t (W i) := by
      change z t = w (projIcc 0 T.val T.property.le t) at ht
      rw [projIcc_of_mem _ htT] at ht
      exact ht.trans (hpol i t ⟨hm.1.le,hm.2⟩ htT)
    exact he.trans (congrArg (fun q => q-v t) hv)
  have hdz (i : Fin A.slabCount) : ⇑(dz-dv) =ᵐ[volume.restrict (A.slab i)]
      fun t => J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))-dv t := by
    filter_upwards [hDX i,(Lp.coeFn_sub dz dv).filter_mono (ae_mono (hμ i))] with t ht he
    exact he.trans (congrArg (fun q => q-dv t) ht)
  have hvalue := A.sum_slab_energy_of_ae_internal (z-v) _ hz
  have hderiv := A.sum_slab_energy_of_ae_internal (dz-dv) _ hdz
  have henergy : ‖heatAmbientGraphPointInternal n₂ Ω T X-heatAmbientGraphPointInternal n₂ Ω T fine‖^2 =
      ‖z-v‖^2+‖dz-dv‖^2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    change (‖dz-dv‖^2+‖z-v‖^2)+
      ‖heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T (heatAmbientAsWeakGraphInternal n₂ Ω T X)-
        heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T (heatAmbientAsWeakGraphInternal n₂ Ω T fine)‖^2 = _
    rw [htraceX,htraceFine,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,add_comm]
  rw [henergy,← hvalue,← hderiv,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_of_le (A.cut_strictMono i.castSucc_lt_succ).le,
    intervalIntegral.integral_of_le (A.cut_strictMono i.castSucc_lt_succ).le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]

end SpaceTimeOptimality.Optimality
