module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointFEMeetInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal

/-! Test the actual collocation equation with the trial's own nodal value.
At the right cut this uses continuity into the common reduced spatial space. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem oneDimRadauCollocationEquation_nodal_energy
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain)
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃ P : PolynomialModule ℝ (SpatialH10 ⟨1, by decide⟩ domain.openDomain),
      (∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u ⟨t, ht⟩ =
            PolynomialModule.eval t P) ∧
      ∀ a : Fin (k.val - 2 + 2),
        let t := Q.time.rightRadauNode i (k.val - 2) a
        let v := PolynomialModule.eval t P
        inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val
          v.value.val + ‖SpatialH10.gradient ⟨1, by decide⟩ domain.openDomain v‖ ^ 2 =
        inner ℝ (PolynomialModule.eval t
          (heatTemporalProjectLoadOnSlab ⟨1, by decide⟩ domain.openDomain
            tEnd Q.time k.val load i).val) v.value.val) := by
  letI : Fact (Bornology.IsBounded
    (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  obtain ⟨P, ⟨hdeg, hFE, htrace⟩, _⟩ :=
    oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal
      domain rootCount tEnd Q p k u i
  obtain ⟨early, last⟩ := hu.2 i P hdeg hFE htrace
  obtain ⟨f, ⟨hrep, hred⟩, _⟩ :=
    oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal
      domain rootCount tEnd Q p k u
  have hf := (oneDimRadauTrialContinuousRepresentative_iff
    domain rootCount tEnd Q p k u f).mpr hrep
  rw [hf] at hred
  refine ⟨P, htrace, ?_⟩
  intro a
  dsimp only
  rw [← oneDimRadauCollocationEquation_fderiv_apply_one_internal,
    ← real_inner_self_eq_norm_sq]
  by_cases ha : a = Fin.last (k.val - 2 + 1)
  · subst a
    rw [Q.time.rightRadauNode_last]
    apply last
    have h := hred i
    rw [htrace _ ⟨(Q.time.cut_strictMono i.castSucc_lt_succ).le, le_rfl⟩] at h
    exact h
  · exact early a ha _ (hFE _ (Q.time.rightRadauNode_mem_slab i (k.val - 2) a))

end SpaceTimeOptimality.Optimality
