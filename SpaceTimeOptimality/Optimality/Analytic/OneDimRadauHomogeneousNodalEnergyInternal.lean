module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauNodalEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlabProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialEvalInjectiveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRestrictLoadToSlabPropertiesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2ProjectionProperties
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointFEMeetInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeCharacterization
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal

/-! Actual zero load and zero initial trace in the one-dimensional Radau nodal energy equation. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The actual slab projection of the zero Bochner load is the zero
coefficient polynomial. -/
theorem heatTemporalProjectLoadOnSlab_zero_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) (P : TimePartition tEnd)
    (j : ℕ) (i : Fin P.slabCount) :
    (heatTemporalProjectLoadOnSlab n Ω tEnd P j
      (0 : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))) i).val = 0 := by
  let z : HeatTemporalPolynomialLe n Ω j := ⟨0, by simp⟩
  have hrestrict : heatRestrictLoadToSlab n Ω tEnd P
      (0 : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 tEnd.val))) i = 0 := by
    have hAE : (0 : ℝ → SpatialL2 n Ω) =ᵐ[
        volume.restrict (Ioo 0 tEnd.val)]
        ((0 : Lp (SpatialL2 n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val))) : ℝ → SpatialL2 n Ω) :=
      (Lp.coeFn_zero _ _ _).symm
    rw [heatRestrictLoadToSlab_eq_toLp_of_ae n Ω tEnd P 0 i
      (0 : ℝ → SpatialL2 n Ω) MemLp.zero hAE]
    exact MemLp.toLp_zero _
  have hzero : z.evalLp (P.cut i.castSucc) (P.cut i.succ) = 0 := by
    simp [HeatTemporalPolynomialLe.evalLp, z]
  have hproject := heatTemporalProjectLoadOnSlab_evalLp_eq_projection_internal
    n Ω tEnd P j 0 i
  rw [hrestrict, map_zero] at hproject
  have hz : z = heatTemporalProjectLoadOnSlab n Ω tEnd P j 0 i :=
    (HeatTemporalPolynomialLe.evalLp_injective_on_partition_slab_internal
      P i) (hzero.trans hproject.symm)
  exact congrArg Subtype.val hz.symm

/-- The physical spatial projection of zero gives the homogeneous initial
trace of a collocation solution. -/
theorem oneDimRadauCollocationEquation_zero_initial_trace_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p k 0 0 u) :
    oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u = 0 := by
  have h := hu.1
  rw [oneDimSpatialL2Projection_eq_starProjection, map_zero] at h
  exact h

/-- Every physical Radau node of a zero-load collocation solution has the
homogeneous derivative-plus-gradient energy equation. The witness is the
actual degree-bounded slab polynomial of the trial. -/
theorem oneDimRadauCollocationEquation_zero_nodal_energy_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k)
    (hu : oneDimRadauCollocationEquation domain rootCount tEnd Q p k 0 0 u)
    (i : Fin Q.time.slabCount) :
    (letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨domain.openDomain_isBounded⟩
    ∃ P : PolynomialModule ℝ (SpatialH10 ⟨1, by decide⟩ domain.openDomain),
      (∀ m, k.val < m → P.coeff m = 0) ∧
      (∀ t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u ⟨t, ht⟩ =
            PolynomialModule.eval t P) ∧
      ∀ a : Fin (k.val - 2 + 2),
        let t := Q.time.rightRadauNode i (k.val - 2) a
        let v := PolynomialModule.eval t P
        inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val
          v.value.val + ‖SpatialH10.gradient ⟨1, by decide⟩ domain.openDomain v‖ ^ 2 =
        0) := by
  letI : Fact (Bornology.IsBounded
    (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  obtain ⟨P, ⟨hdegree, hFE, htrace⟩, _⟩ :=
    oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal
      domain rootCount tEnd Q p k u i
  obtain ⟨early, last⟩ := hu.2 i P hdegree hFE htrace
  obtain ⟨f, ⟨hrep, hred⟩, _⟩ :=
    oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal
      domain rootCount tEnd Q p k u
  have hf := (oneDimRadauTrialContinuousRepresentative_iff
    domain rootCount tEnd Q p k u f).mpr hrep
  rw [hf] at hred
  refine ⟨P, hdegree, htrace, ?_⟩
  intro a
  dsimp only
  rw [← oneDimRadauCollocationEquation_fderiv_apply_one_internal,
    ← real_inner_self_eq_norm_sq]
  have hstage : inner ℝ
        ((fderiv ℝ (fun t : ℝ => PolynomialModule.eval t P)
          (Q.time.rightRadauNode i (k.val - 2) a) (1 : ℝ)).value.val)
        (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a) P).value.val +
      inner ℝ
        (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
          (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a) P))
        (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
          (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a) P)) =
      inner ℝ
        (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a)
          (heatTemporalProjectLoadOnSlab ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
            tEnd Q.time k.val 0 i).val)
        (PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a) P).value.val := by
    by_cases ha : a = Fin.last (k.val - 2 + 1)
    · subst a
      rw [Q.time.rightRadauNode_last]
      apply last
      have h := hred i
      rw [htrace _ ⟨(Q.time.cut_strictMono i.castSucc_lt_succ).le, le_rfl⟩] at h
      exact h
    · exact early a ha _ (hFE _ (Q.time.rightRadauNode_mem_slab i (k.val - 2) a))
  rw [heatTemporalProjectLoadOnSlab_zero_internal] at hstage
  simpa using hstage

end SpaceTimeOptimality.Optimality
