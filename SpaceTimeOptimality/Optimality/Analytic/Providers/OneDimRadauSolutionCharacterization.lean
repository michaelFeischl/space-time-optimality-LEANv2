module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSolution

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality.Provider

theorem oneDimRadauSolution_iff
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    {p : {q : ℕ // 1 ≤ q}} {k : {q : ℕ // 2 ≤ q}}
    {Cgrad : {c : ℝ // 1 ≤ c}} {CrCFL : {c : ℝ // 0 < c}}
    {Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd}
    {hQ₀ : Q₀.IsAdmissible Cgrad CrCFL}
    {Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀}
    {load : Lp (SpatialL2 ⟨1, by decide⟩ domain.openDomain)
      2 (volume.restrict (Ioo 0 tEnd.val))}
    {u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain}
    {u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q.val p k} :
    oneDimRadauCollocationEquation domain rootCount tEnd Q.val p k load u₀ u ↔
      u = oneDimRadauSolution domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ :=
by
  let h := SpaceTimeOptimality.Optimality.oneDimRadauCollocation_existsUnique
    domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀
  have hc := Classical.choose_spec h
  constructor
  · exact hc.2 u
  · intro hu
    rw [hu]
    exact hc.1

end SpaceTimeOptimality.Optimality.Provider
