module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialSlabTraceInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceTreeMeetInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor

/-! Actual reduced-space endpoint values of one-dimensional Radau trial classes. -/

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The unique continuous representative of a global trial `L²(V)` class
takes every actual right-cut value in the corresponding reduced FE space. -/
theorem oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
    ∃! f : ContinuousMap (Icc (0 : ℝ) tEnd.val)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ = (u.val.val : ℝ →
            SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t) ∧
      (∀ i : Fin Q.time.slabCount,
        f ⟨Q.time.cut i.succ, by
          constructor
          · rw [← Q.time.cut_zero]
            exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
          · rw [← Q.time.cut_last]
            exact Q.time.cut_strictMono.monotone (Fin.le_last _)⟩ ∈
          oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i))) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  obtain ⟨f, hf, hunique⟩ :=
    oneDimRadauTrial_continuousRepresentative_existsUnique_internal
      domain rootCount tEnd Q p k u
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · intro i
    have hcut (c : Fin (Q.time.slabCount + 1)) :
        Q.time.cut c ∈ Icc (0 : ℝ) tEnd.val := by
      constructor
      · rw [← Q.time.cut_zero]
        exact Q.time.cut_strictMono.monotone (Fin.zero_le _)
      · rw [← Q.time.cut_last]
        exact Q.time.cut_strictMono.monotone (Fin.le_last _)
    let x : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
      f ⟨Q.time.cut i.succ, hcut i.succ⟩
    obtain ⟨P, _, hPFE, hPeq, _⟩ :=
      oneDimRadauTrial_slabTrace_internal
        domain rootCount tEnd Q p k u i f hf
    have hiFE : x ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
      have hab := Q.time.cut_strictMono i.castSucc_lt_succ
      have hright : Q.time.cut i.succ ∈ Q.time.slab i := ⟨hab, le_rfl⟩
      have hrightClosed : Q.time.cut i.succ ∈
          Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) := ⟨hab.le, le_rfl⟩
      change f ⟨Q.time.cut i.succ, hcut i.succ⟩ ∈ _
      rw [hPeq _ hrightClosed (hcut i.succ)]
      exact hPFE _ hright
    by_cases hnext : i.val + 1 < Q.time.slabCount
    · let next : Fin Q.time.slabCount := ⟨i.val + 1, hnext⟩
      obtain ⟨R, _, _, hReq, hRFEleft⟩ :=
        oneDimRadauTrial_slabTrace_internal
          domain rootCount tEnd Q p k u next f hf
      have hleftClosed : Q.time.cut next.castSucc ∈
          Icc (Q.time.cut next.castSucc) (Q.time.cut next.succ) :=
        ⟨le_rfl, (Q.time.cut_strictMono next.castSucc_lt_succ).le⟩
      have hnextFE :
          f ⟨Q.time.cut next.castSucc, hcut next.castSucc⟩ ∈
            oneDimConformingFESpace domain rootCount p (Q.spatial next) := by
        rw [hReq _ hleftClosed (hcut next.castSucc)]
        exact hRFEleft
      have hcutEq : Q.time.cut next.castSucc = Q.time.cut i.succ := by rfl
      have hnextFE' : x ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial next) := by
        simpa only [x, hcutEq] using hnextFE
      have hmeet := oneDimConformingFESpace_mem_treeMeet_internal
        domain rootCount p (Q.spatial i) (Q.spatial next) x hiFE hnextFE'
      simpa [OneDimSpaceTimeMesh.reducedSpatial, hnext, next, x] using hmeet
    · simpa [OneDimSpaceTimeMesh.reducedSpatial, hnext, x] using hiFE
  · intro g hg
    exact hunique g hg.1

end SpaceTimeOptimality.Optimality
