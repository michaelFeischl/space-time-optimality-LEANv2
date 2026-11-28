module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeInternal

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem Provider.oneDimRadauTrialContinuousRepresentative_existsUnique
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    {Q : OneDimSpaceTimeMesh domain rootCount tEnd}
    {p : {q : ℕ // 1 ≤ q}} {k : {q : ℕ // 2 ≤ q}}
    {u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k} :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
    ∃! f : ContinuousMap (Icc (0 : ℝ) tEnd.val)
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      ∀ᵐ t ∂(volume.restrict (Ioo 0 tEnd.val)),
        ∀ ht : t ∈ Icc (0 : ℝ) tEnd.val,
          f ⟨t, ht⟩ = (u.val.val : ℝ →
            SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) t) :=
by exact oneDimRadauTrial_continuousRepresentative_existsUnique_internal domain rootCount tEnd Q p k u

end SpaceTimeOptimality.Optimality
