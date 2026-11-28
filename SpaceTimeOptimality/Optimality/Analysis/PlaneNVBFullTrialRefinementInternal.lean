module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedFullGalerkinInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal

/-! Reachable planar refinements preserve the entire trial, its continuous
representative and its actual FTC graph, including arbitrary initial data. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

private theorem cut_mem_global (I : TimePartition T) (j : Fin (I.slabCount+1)) : I.cut j ∈ Icc 0 T.val :=
  ⟨I.cut_zero ▸ I.cut_strictMono.monotone (Fin.zero_le j),
   I.cut_last ▸ I.cut_strictMono.monotone (Fin.le_last j)⟩

private theorem initial_eval (P : Q.trialStageInternal p k) :
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    (Q.trialStageAmbientInternal p k P).1 ⟨0,le_rfl,T.property.le⟩ =
      PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i) := by
  intro i
  have hz : Q.time.cut i.castSucc = 0 := Q.time.cut_zero
  rw [hz]
  exact (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.1 i 0
    ⟨hz.le,(cut_mem_global Q.time i.succ).1⟩ _

/-- A full stage, with any incoming value, realizes exactly the same
continuous representative and FTC object after reachable refinement. -/
theorem trialStage_refine_ambient_internal
    (reach : Relation.ReflTransGen (RefinementStepInternal k) Q U) (P : Q.trialStageInternal p k) :
    ∃ R : U.trialStageInternal p k,
      U.trialStageAmbientInternal p k R = Q.trialStageAmbientInternal p k P := by
  classical
  choose parent sub history using (reachable_parent_internal reach).2
  let R (j : Fin U.time.slabCount) := P.val (parent j)
  have hP := (Q.mem_trialStageInternal_iff p k P.val).mp P.property
  have hw := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1
  have closed (j : Fin U.time.slabCount) : Icc (U.time.cut j.castSucc) (U.time.cut j.succ) ⊆
      Icc (Q.time.cut (parent j).castSucc) (Q.time.cut (parent j).succ) := by
    have ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp (sub j)
    exact Icc_subset_Icc ends.2 ends.1
  have value (j : Fin U.time.slabCount) (t : ℝ) (ht : t ∈ Icc (U.time.cut j.castSucc) (U.time.cut j.succ))
      (hT : t ∈ Icc 0 T.val) : (Q.trialStageAmbientInternal p k P).1 ⟨t,hT⟩ =
        PolynomialModule.eval t (R j) := hw.1 (parent j) t (closed j ht) hT
  have active (j : Fin U.time.slabCount) (t : ℝ) (ht : t ∈ Icc (U.time.cut j.castSucc) (U.time.cut j.succ)) :
      PolynomialModule.eval t (R j) ∈ planeNVBConformingFESubmoduleInternal p (U.spatial j) := by
    have incl := (Q.spatial (parent j)).feSpace_subset_of_history_internal (U.spatial j) p
      ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (history j))
    rw [←planeNVBConformingFESubmodule_coe_internal,←planeNVBConformingFESubmodule_coe_internal] at incl
    exact incl (hP.2.1 (parent j) t (closed j ht))
  have matching (j l : Fin U.time.slabCount) (eq : j.succ = l.castSucc) :
      PolynomialModule.eval (U.time.cut j.succ) (R j) = PolynomialModule.eval (U.time.cut l.castSucc) (R l) := by
    have right := value j _ ⟨(U.time.cut_strictMono j.castSucc_lt_succ).le,le_rfl⟩ (cut_mem_global U.time j.succ)
    have left := value l _ ⟨le_rfl,(U.time.cut_strictMono l.castSucc_lt_succ).le⟩ (cut_mem_global U.time l.castSucc)
    rw [←right,←left]
    congr 1
    exact Subtype.ext (congrArg U.time.cut eq)
  have reduced (j : Fin U.time.slabCount) : PolynomialModule.eval (U.time.cut j.succ) (R j) ∈
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal U.time U.spatial j) := by
    have cur := active j _ ⟨(U.time.cut_strictMono j.castSucc_lt_succ).le,le_rfl⟩
    by_cases hn : j.val+1 < U.time.slabCount
    · let l : Fin U.time.slabCount := ⟨j.val+1,hn⟩
      have nxt := active l _ ⟨le_rfl,(U.time.cut_strictMono l.castSucc_lt_succ).le⟩
      rw [←matching j l (Fin.ext rfl)] at nxt
      simp only [planeNVBReducedSpatialInternal,dite_eq_left hn,planeNVBCommonCoarseningFESubmodule_eq_inf_internal]
      exact ⟨cur,nxt⟩
    · simpa only [planeNVBReducedSpatialInternal,dite_eq_right hn] using cur
  let s : U.trialStageInternal p k :=
    ⟨R,fun j n hn => hP.1 (parent j) n hn,active,reduced,matching⟩
  refine ⟨s,((U.trialStage_ambient_existsUnique_internal p k s).choose_spec.2 _ ?_).symm⟩
  exact ⟨value,hw.2.1,fun j =>
    (hw.2.2 (parent j)).filter_mono (ae_mono (Measure.restrict_mono_set volume (sub j)))⟩

/-- The actual uniquely selected coarse Radau solve belongs to the full
coarse trial with its prescribed incoming value, including its FTC derivative. -/
theorem selectedAmbient_fullTrial_internal
    (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let u := planeNVBSelectedAmbientXInternal Q.time Q.spatial (k.val-2) p x hx f
    ∃ P : Q.trialStageInternal p k, (Q.trialStageAmbientInternal p k P).2 = u ∧
      PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i) = x := by
  intro i u
  let solve := planeNVB_projectedTime_existsUnique_internal Q.time Q.spatial (k.val-2) p x hx f
  let B := solve.choose
  have hB := solve.choose_spec.1
  have h := hB.choose_spec
  have hk : k.val-2+2 = k.val := Nat.sub_add_cancel k.property
  have stage : B ∈ Q.trialStageInternal p k := by
    refine ⟨fun j n hn => (h.2 j).1.1 n (hk ▸ hn),?_,fun j => (h.2 j).1.2.2.2.1,?_⟩
    · intro j t _
      apply heatPolynomialModule_eval_mem_submodule_internal
      exact heatPolynomialModule_coeff_mem_submodule_of_eval_mem_Ioo_internal _ (B j)
        _ _ (Q.time.cut_strictMono j.castSucc_lt_succ) (fun s hs => (h.2 j).1.2.2.1 s ⟨hs.1,hs.2.le⟩)
    · intro j l hjl
      rw [(h.2 j).2,(h.2 l).1.2.1,hjl]
  let P : Q.trialStageInternal p k := ⟨B,stage⟩
  let cont := heatPhysicalProjectedTime_continuousRepresentative_internal n₂ Ω Q.time (k.val-2) _ _ x f B hB
  let ambient := heatPhysicalProjectedTime_ambient_existsUnique_internal n₂ Ω Q.time (k.val-2) _ _ x f B hB
  have he := (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.2
    (cont.choose,u) ⟨cont.choose_spec.1,ambient.choose_spec.1⟩
  exact ⟨P,(congrArg Prod.snd he).symm,((h.2 i).1.2.1).trans h.1⟩

/-- A reachable fine grid contains the actual coarse solution as a full
trial comparator with exactly the same graph, polynomial initial value and H trace. -/
theorem selectedAmbient_fineTrial_internal
    (reach : Relation.ReflTransGen (RefinementStepInternal k) Q U)
    (x : SpatialH10 n₂ Ω) (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let i : Fin U.time.slabCount := ⟨0,U.time.slabCount_pos⟩
    let u := planeNVBSelectedAmbientXInternal Q.time Q.spatial (k.val-2) p x hx f
    x ∈ planeNVBConformingFESpace p (U.spatial i) ∧
    ∃ R : U.trialStageInternal p k,
      let y := (U.trialStageAmbientInternal p k R).2
      y = u ∧ heatAmbientGraphPointInternal n₂ Ω T y = heatAmbientGraphPointInternal n₂ Ω T u ∧
        PolynomialModule.eval (U.time.cut i.castSucc) (R.val i) = x ∧
        heatWeakTimeGraphTraceZeroLinearInternal n₂ Ω T (heatAmbientAsWeakGraphInternal n₂ Ω T y) = x.value.val := by
  intro i u
  refine ⟨first_fe_of_reachable_internal k reach p hx,?_⟩
  obtain ⟨P,hP,hxP⟩ := Q.selectedAmbient_fullTrial_internal p k x hx f
  obtain ⟨R,hR⟩ := Q.trialStage_refine_ambient_internal U p k reach P
  have he := (congrArg Prod.snd hR).trans hP
  have hzero := initial_eval U p k R
  rw [hR] at hzero
  refine ⟨R,he,congrArg (heatAmbientGraphPointInternal n₂ Ω T) he,
    hzero.symm.trans ((initial_eval Q p k P).trans hxP),?_⟩
  rw [he]
  exact planeNVBSelectedAmbient_initialTrace_internal Q.time Q.spatial (k.val-2) p x hx f

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
