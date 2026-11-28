module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauIncomingStageInterpolationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauLocalStageReconstructionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialOfMatchingSlabsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauInitialTraceZeroIffVZeroInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal

/-! Every complete vector of ordinary and reduced Radau stage values occurs
in a homogeneous, continuous FE trial. Initial values propagate from the
previous outgoing slot when the spatial space changes. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

theorem oneDimRadauTrial_exists_of_global_stages_internal
    (s : ∀ i l, oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃ v : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k,
      oneDimRadauTrialInitialHTrace domain roots T Q p k v=0 ∧
      ∀ i l, let t := Q.time.rightRadauNode i (k.val-2) l
        ∀ ht : t∈Icc 0 T.val, oneDimRadauTrialContinuousRepresentative domain roots T Q p k v ⟨t,ht⟩ = (s i l).val := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let V := SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let last := Fin.last (k.val-2+1)
  let prev (i : Fin Q.time.slabCount) : Fin Q.time.slabCount := ⟨i.val-1, (Nat.sub_le i.val 1).trans_lt i.isLt⟩
  let left (i : Fin Q.time.slabCount) : V := if i.val=0 then 0 else (s (prev i) last).val
  have hmem (M : OneDimForestMesh domain roots) (z : V) :=
    Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p M) z
  have hend (i) : (s i last).val ∈ oneDimConformingFESpace domain roots p (Q.reducedSpatial i) := by
    apply (hmem _ _).mp
    have inc : oneDimRadauLocalStageSpaceInternal domain roots T Q p k i last ≤
        oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i) := by
      simp [oneDimRadauLocalStageSpaceInternal,last]
    exact inc (s i last).property
  have hleft (i) : left i ∈ oneDimConformingFESpace domain roots p (Q.spatial i) := by
    by_cases h : i.val=0
    · simpa only [left,if_pos h] using (hmem (Q.spatial i) _).mp (Submodule.zero_mem _)
    · have he : (prev i).val+1=i.val := by dsimp [prev]; omega
      have lt : (prev i).val+1 < Q.time.slabCount := he ▸ i.isLt
      have hi : (⟨(prev i).val+1,lt⟩:Fin Q.time.slabCount)=i := Fin.ext he
      simpa only [left,if_neg h,hi] using Q.reducedFE_subset_next p (prev i) lt (hend (prev i))
  have hstage (i l) : (s i l).val ∈ oneDimConformingFESpace domain roots p (Q.spatial i) := by
    by_cases h : l=last
    · subst l; exact Q.reducedFE_subset_current p i (hend i)
    · apply (hmem _ _).mp
      have hl : l ≠ Fin.last (k.val-2+1) := h
      have inc : oneDimRadauLocalStageSpaceInternal domain roots T Q p k i l ≤
          oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i) := by
        simp [oneDimRadauLocalStageSpaceInternal,hl]
      exact inc (s i l).property
  have H (i) := oneDimRadau_incomingStage_existsUnique_internal domain roots T Q p k i
    (left i) (fun l => (s i l).val) (hleft i) (hstage i) (hend i)
  let P (i) := (H i).choose.val
  have h (i) := (H i).choose_spec.1
  have hmatch (i j : Fin Q.time.slabCount) (hij : i.succ=j.castSucc) :
      PolynomialModule.eval (Q.time.cut i.succ) (P i)=PolynomialModule.eval (Q.time.cut j.castSucc) (P j) := by
    have he : i.val+1=j.val := congrArg Fin.val hij
    have hp : prev j=i := Fin.ext (by dsimp [prev]; omega)
    have hj : j.val≠0 := by omega
    have hlast := (h i).2.1 last
    rw [show Q.time.rightRadauNode i (k.val-2) last=Q.time.cut i.succ from Q.time.rightRadauNode_last i _] at hlast
    exact hlast.trans ((show (s i last).val=left j by
      unfold left
      rw [if_neg hj]
      exact congrArg (fun j => (s j last).val) hp.symm).trans (h j).1.symm)
  obtain ⟨v,hv⟩ := oneDimRadauTrial_exists_of_matching_slab_polynomials domain roots T Q p k P
    (fun i => (H i).choose.property) (fun i => (h i).2.2.1) hmatch
  refine ⟨v,?_,fun i l ht => ?_⟩
  · apply (oneDimRadauTrialInitialHTrace_eq_zero_iff_V_zero_internal domain roots T Q p k v).mpr
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    have hzero : Q.time.cut i.castSucc=0 := Q.time.cut_zero
    have ht : (0:ℝ)∈Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := by
      rw [hzero]; exact ⟨le_rfl,hzero ▸ (Q.time.cut_strictMono i.castSucc_lt_succ).le⟩
    have ht0 := congrArg (fun t : ℝ => PolynomialModule.eval t (P i)) hzero.symm
    exact (hv i 0 ht ⟨le_rfl,T.property.le⟩).trans (ht0.trans ((h i).1.trans (if_pos rfl)))
  · have htI := Q.time.rightRadauNode_mem_slab i (k.val-2) l
    exact (hv i _ ⟨htI.1.le,htI.2⟩ ht).trans ((h i).2.1 l)

end SpaceTimeOptimality.Optimality
