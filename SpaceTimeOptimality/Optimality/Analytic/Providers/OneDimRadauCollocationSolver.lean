module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

theorem oneDimRadauCollocation_existsUnique
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}} {Q : OneDimSpaceTimeMesh domain rootCount tEnd}
    {p : {q : ℕ // 1 ≤ q}} {k : {q : ℕ // 2 ≤ q}}
    {load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val))}
    {u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain} :
    ∃! u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k,
      oneDimRadauCollocationEquation domain rootCount tEnd Q p k load u₀ u :=
  oneDimRadauCollocation_existsUnique_allDegrees_internal domain rootCount tEnd Q p k load u₀

end SpaceTimeOptimality.Optimality.Provider
