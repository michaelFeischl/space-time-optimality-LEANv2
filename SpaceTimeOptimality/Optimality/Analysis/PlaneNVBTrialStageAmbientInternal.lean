module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientCharacterization
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousGraphTrialInternal

/-! Every full planar conforming polynomial trial determines one actual
continuous value and ambient FTC field, including its unrestricted initial trace. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- A homogeneous stage is exactly a full conforming stage with zero
incoming initial value; the full space imposes no initial datum. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_eq_zero_initial_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Fin Q.time.slabCount → PolynomialModule ℝ V₂) :
    P ∈ Q.homogeneousTrialStageInternal p k ↔ P ∈ Q.trialStageInternal p k ∧
      PolynomialModule.eval (Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc)
        (P ⟨0,Q.time.slabCount_pos⟩) = 0 := by
  rw [Q.mem_homogeneousTrialStageInternal_iff,Q.mem_trialStageInternal_iff]
  constructor
  · rintro ⟨hd,ha,hr,hm,hzero⟩
    exact ⟨⟨hd,ha,hr,hm⟩,hzero⟩
  · rintro ⟨⟨hd,ha,hr,hm⟩,hzero⟩
    exact ⟨hd,ha,hr,hm,hzero⟩

/-- The full actual trial, including every possible initial FE value,
has a uniquely determined continuous representative and genuine FTC field. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStage_ambient_existsUnique_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    ∃! z : C(Icc (0 : ℝ) T.val, V₂) × HeatAmbientXFTCIntersection n₂ Ω T,
      (∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
        ∀ ht : t ∈ Icc 0 T.val, z.1 ⟨t, ht⟩ = PolynomialModule.eval t (P.val i)) ∧
      ((show Lp V₂ 2 μT from z.2.val.1) =ᵐ[μT]
        fun t => z.1 (projIcc 0 T.val T.property.le t)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Q.time.slab i),
        (show Lp (SpatialH10Dual n₂ Ω) 2 μT from z.2.val.2.val.2) t =
          J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i)))) := by
  exact ⟨Q.trialStageAmbientInternal p k P,
    (Q.trialStageAmbient_iff p k P _).2 rfl,
    fun z hz => (Q.trialStageAmbient_iff p k P z).1 hz⟩

/-- The actual H trace of the full trial field is its polynomial incoming
FE value, with no zero-trace restriction or trace premise. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStageAmbient_initialTrace_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) :
    let z := Q.trialStageAmbientInternal p k P
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T
      (heatAmbientAsWeakGraphInternal n₂ Ω T z.2) =
      (PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i)).value.val := by
  intro z i
  have hz := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1
  have hi : Q.time.cut i.castSucc = 0 := Q.time.cut_zero
  have hmem : 0 ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := by
    rw [hi]
    exact ⟨le_rfl,(hi ▸ Q.time.cut_strictMono i.castSucc_lt_succ).le⟩
  have hvalue := hz.1 i 0 hmem ⟨le_rfl,T.property.le⟩
  rw [heatAmbient_trace_of_continuous_value_internal n₂ Ω T z.2 z.1 hz.2.1]
  rw [hi]
  exact congrArg (fun v : V₂ => v.value.val) hvalue

/-- The actual value of the chosen full-trial field is its prescribed
polynomial on every physical slab. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStageAmbient_value_slab_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) (i : Fin Q.time.slabCount) :
    (show Lp V₂ 2 μT from (Q.trialStageAmbientInternal p k P).2.val.1)
      =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t (P.val i) := by
  let z := Q.trialStageAmbientInternal p k P
  have hz := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1
  have hμ := Q.time.radauAdjoint_slab_measure_le_global_internal i
  filter_upwards [hz.2.1.filter_mono (ae_mono hμ),
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hv ht
  have hcc : t ∈ Icc 0 T.val :=
    ⟨(by rw [← Q.time.cut_zero];
         exact (Q.time.cut_strictMono.monotone (Fin.zero_le _)).trans ht.1.le),
      (by rw [← Q.time.cut_last];
          exact ht.2.trans (Q.time.cut_strictMono.monotone (Fin.le_last _)))⟩
  have hv' : (show Lp V₂ 2 μT from z.2.val.1) t = z.1 ⟨t,hcc⟩ := by
    change (show Lp V₂ 2 μT from z.2.val.1) t =
      z.1 (projIcc 0 T.val T.property.le t) at hv
    simpa only [projIcc_of_mem _ hcc] using hv
  exact hv'.trans (hz.1 i t ⟨ht.1.le,ht.2⟩ hcc)

/-- Every member of the entire homogeneous graph trial is represented by
one full trial stage whose actual incoming value is zero. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousGraphTrial_fullStage_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (x : Q.homogeneousGraphTrialInternal p k) :
    ∃ P : Q.trialStageInternal p k,
      heatAmbientGraphPointInternal n₂ Ω T (Q.trialStageAmbientInternal p k P).2 = x.val ∧
      PolynomialModule.eval (Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc)
        (P.val ⟨0,Q.time.slabCount_pos⟩) = 0 := by
  obtain ⟨P,v,hv,hzero,hcoord⟩ := (Q.mem_homogeneousGraphTrialInternal_iff p k x.val).mp x.property
  have hP := (Q.homogeneousTrialStage_eq_zero_initial_internal p k P.val).mp P.property
  let R : Q.trialStageInternal p k := ⟨P.val,hP.1⟩
  let X := (Q.trialStageAmbientInternal p k R).2
  let w := heatAmbientAsWeakGraphInternal n₂ Ω T X
  have hw : ∀ i, (show Lp V₂ 2 μT from w.val) =ᵐ[volume.restrict (Q.time.slab i)]
      fun t => PolynomialModule.eval t (P.val i) := fun i => Q.trialStageAmbient_value_slab_internal p k R i
  have hwzero : heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T w = 0 := by
    have ht := Q.trialStageAmbient_initialTrace_internal p k R
    change heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T w =
      (PolynomialModule.eval (Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc)
        (P.val ⟨0,Q.time.slabCount_pos⟩)).value.val at ht
    rw [hP.2] at ht
    exact ht
  let H := Q.homogeneousTrialStage_weakGraph_existsUnique_internal p k P
  have eq : w = v := (H.choose_spec.2 w ⟨hw,hwzero⟩).trans
    (H.choose_spec.2 v ⟨hv,hzero⟩).symm
  refine ⟨R,?_,hP.2⟩
  change heatAmbientGraphPointInternal n₂ Ω T X = x.val
  rw [←heatWeakGraphCoordinateLinear_asWeak_internal n₂ Ω T X]
  exact (congrArg (heatWeakGraphCoordinateLinearInternal n₂ Ω T) eq).trans hcoord

end SpaceTimeOptimality.Optimality
