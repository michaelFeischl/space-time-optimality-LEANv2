module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialContinuousRepresentativeWellDefined

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def oneDimRadauTrialContinuousRepresentative
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) :
    (letI : Fact (Bornology.IsBounded
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        ⟨domain.openDomain_isBounded⟩
     ContinuousMap (Icc (0 : ℝ) tEnd.val)
       (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)) := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact Classical.choose
    (oneDimRadauTrialContinuousRepresentative_existsUnique
      domain rootCount tEnd Q p k u)

end SpaceTimeOptimality.Optimality
