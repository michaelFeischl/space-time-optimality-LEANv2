module
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialInitialHTrace
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra

public section
open TopologicalSpace MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

/-- The H-valued initial trace vanishes exactly when the canonical V representative vanishes at time zero. -/
theorem oneDimRadauTrialInitialHTrace_eq_zero_iff_V_zero_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u = 0 ↔
      (letI : Fact (Bornology.IsBounded
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
      oneDimRadauTrialContinuousRepresentative domain rootCount tEnd Q p k u
        ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩ = 0) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  let V := SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
  let v : V := oneDimRadauTrialContinuousRepresentative
    domain rootCount tEnd Q p k u ⟨0, ⟨le_rfl, tEnd.property.le⟩⟩
  have htrace : oneDimRadauTrialInitialHTrace domain rootCount tEnd Q p k u =
      v.value.val := rfl
  have hzero : (0 : V).value.val = 0 := by
    simpa only [spatialH10ValueLinear_apply] using
      (spatialH10ValueLinear ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain).map_zero
  rw [htrace]
  constructor
  · intro h
    change v = 0
    have hinj : Function.Injective (SpatialH10.value : V →
        SpatialH10ValueDomain ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) := by
      intro a b hab
      cases a with | mk av =>
      cases b with | mk bv =>
      cases hab
      rfl
    apply hinj
    apply Subtype.ext
    exact h.trans hzero.symm
  · intro h
    change v = 0 at h
    rw [h]
    exact hzero

end SpaceTimeOptimality.Optimality
