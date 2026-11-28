module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousTrialAmbientInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEIntersectionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeRefinementInternal

/-! Every actual homogeneous trial polynomial family persists under planar
space-time refinement, with the identical global L² value. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
  {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem fe_mono (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {d : ℕ // 1 ≤ d})
    (h : Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep M N) :
    planeNVBConformingFESubmoduleInternal p M ≤ planeNVBConformingFESubmoduleInternal p N := by
  have hs := M.feSpace_subset_of_history_internal N p
    ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp h)
  rwa [← planeNVBConformingFESubmodule_coe_internal,
    ← planeNVBConformingFESubmodule_coe_internal] at hs

private theorem slab_global (I : TimePartition T) (i : Fin I.slabCount) {t : ℝ}
    (ht : t ∈ Icc (I.cut i.castSucc) (I.cut i.succ)) : t ∈ Icc 0 T.val := by
  constructor
  · rw [← I.cut_zero]
    exact (I.cut_strictMono.monotone (Fin.zero_le _)).trans ht.1
  · rw [← I.cut_last]
    exact ht.2.trans (I.cut_strictMono.monotone (Fin.le_last _))

/-- Refining a physical mesh retains every homogeneous trial, including
its outgoing reduced FE traces and exactly the same global value class. -/
theorem PlaneNVBSpaceTimeMeshV2.homogeneousTrialStage_refine_internal
    (Q U : SpaceTime) (p : {d : ℕ // 1 ≤ d}) (k : {m : ℕ // 2 ≤ m})
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U)
    (P : Q.homogeneousTrialStageInternal p k) :
    ∃ R : U.homogeneousTrialStageInternal p k,
      ∀ v : Lp V₂ 2 μT,
        (∀ i, ⇑v =ᵐ[volume.restrict (Q.time.slab i)] fun t => PolynomialModule.eval t (P.val i)) →
        ∀ j, ⇑v =ᵐ[volume.restrict (U.time.slab j)] fun t => PolynomialModule.eval t (R.val j) := by
  classical
  have hP := (Q.mem_homogeneousTrialStageInternal_iff p k P.val).mp P.property
  have glued := Q.time.planeNVBPolynomialFamily_continuous_existsUnique_internal P.val hP.2.2.2.1
  let w := glued.choose
  have hw := glued.choose_spec.1
  choose parent contained history using (Q.reachable_parent_internal reach).2
  let R (j : Fin U.time.slabCount) := P.val (parent j)
  have closed (j : Fin U.time.slabCount) :
      Icc (U.time.cut j.castSucc) (U.time.cut j.succ) ⊆
        Icc (Q.time.cut (parent j).castSucc) (Q.time.cut (parent j).succ) := by
    have ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono j.castSucc_lt_succ)).mp (contained j)
    exact Icc_subset_Icc ends.2 ends.1
  have hwR (j : Fin U.time.slabCount) (t : ℝ)
      (ht : t ∈ Icc (U.time.cut j.castSucc) (U.time.cut j.succ))
      (hT : t ∈ Icc 0 T.val) : w ⟨t, hT⟩ = PolynomialModule.eval t (R j) :=
    hw (parent j) t (closed j ht) hT
  have active (j : Fin U.time.slabCount) (t : ℝ)
      (ht : t ∈ Icc (U.time.cut j.castSucc) (U.time.cut j.succ)) :
      PolynomialModule.eval t (R j) ∈ planeNVBConformingFESubmoduleInternal p (U.spatial j) :=
    fe_mono _ _ p (history j) (hP.2.1 (parent j) t (closed j ht))
  have matching (j l : Fin U.time.slabCount) (hjl : j.succ = l.castSucc) :
      PolynomialModule.eval (U.time.cut j.succ) (R j) =
        PolynomialModule.eval (U.time.cut l.castSucc) (R l) := by
    have hj : U.time.cut j.succ ∈ Icc (U.time.cut j.castSucc) (U.time.cut j.succ) :=
      ⟨(U.time.cut_strictMono j.castSucc_lt_succ).le, le_rfl⟩
    have hl : U.time.cut j.succ ∈ Icc (U.time.cut l.castSucc) (U.time.cut l.succ) := by
      rw [hjl]
      exact ⟨le_rfl, (U.time.cut_strictMono l.castSucc_lt_succ).le⟩
    have he := (hwR j _ hj (slab_global U.time j hj)).symm.trans
      (hwR l _ hl (slab_global U.time j hj))
    simpa only [hjl] using he
  have reduced (j : Fin U.time.slabCount) :
      PolynomialModule.eval (U.time.cut j.succ) (R j) ∈
        planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal U.time U.spatial j) := by
    have hj := active j (U.time.cut j.succ) ⟨(U.time.cut_strictMono j.castSucc_lt_succ).le, le_rfl⟩
    by_cases hn : j.val + 1 < U.time.slabCount
    · let l : Fin U.time.slabCount := ⟨j.val + 1, hn⟩
      have hjl : j.succ = l.castSucc := Fin.ext rfl
      have hl := active l (U.time.cut l.castSucc) ⟨le_rfl, (U.time.cut_strictMono l.castSucc_lt_succ).le⟩
      rw [← matching j l hjl] at hl
      change PolynomialModule.eval _ _ ∈ planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal U.time U.spatial j)
      simp only [planeNVBReducedSpatialInternal, dif_pos hn]
      rw [planeNVBCommonCoarseningFESubmodule_eq_inf_internal]
      exact ⟨hj, hl⟩
    · simpa only [planeNVBReducedSpatialInternal, dif_neg hn] using hj
  have wzero : w ⟨0, le_rfl, T.property.le⟩ = 0 := by
    let i : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
    have hi : Q.time.cut i.castSucc = 0 := Q.time.cut_zero
    have ht : 0 ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := by
      rw [hi]
      exact ⟨le_rfl, (hi ▸ Q.time.cut_strictMono i.castSucc_lt_succ).le⟩
    have hz : PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i) = 0 := hP.2.2.2.2
    rw [hi] at hz
    exact (hw i 0 ht ⟨le_rfl, T.property.le⟩).trans hz
  have hzero : PolynomialModule.eval
      (U.time.cut (⟨0, U.time.slabCount_pos⟩ : Fin U.time.slabCount).castSucc)
      (R ⟨0, U.time.slabCount_pos⟩) = 0 := by
    let i : Fin U.time.slabCount := ⟨0, U.time.slabCount_pos⟩
    have hi : U.time.cut i.castSucc = 0 := U.time.cut_zero
    have ht : 0 ∈ Icc (U.time.cut i.castSucc) (U.time.cut i.succ) := by
      rw [hi]
      exact ⟨le_rfl, (hi ▸ U.time.cut_strictMono i.castSucc_lt_succ).le⟩
    change PolynomialModule.eval (U.time.cut i.castSucc) (R i) = 0
    rw [hi]
    exact (hwR i 0 ht ⟨le_rfl, T.property.le⟩).symm.trans wzero
  have hR : R ∈ U.homogeneousTrialStageInternal p k :=
    (U.mem_homogeneousTrialStageInternal_iff p k R).mpr
      ⟨fun j m hm => hP.1 (parent j) m hm, active, reduced, matching, hzero⟩
  refine ⟨⟨R, hR⟩, ?_⟩
  intro v hv j
  exact (hv (parent j)).filter_mono (ae_mono (Measure.restrict_mono_set volume (contained j)))

end SpaceTimeOptimality.Optimality
