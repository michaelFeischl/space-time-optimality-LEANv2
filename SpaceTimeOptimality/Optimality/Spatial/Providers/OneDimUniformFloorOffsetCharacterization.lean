module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffset

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider

/-- The chosen offset is exactly the unique first qualifying generation. -/
theorem qualifies_minimal_iff_eq_offset
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {gStar : ℕ} {Cgrad : {c : ℝ // 1 ≤ c}}
    {CrCFL : {c : ℝ // 0 < c}} {s : {t : ℝ // 0 < t}} {q : ℕ} :
    (qualifies domain rootCount gStar Cgrad CrCFL s q ∧
      ∀ p < q, ¬ qualifies domain rootCount gStar Cgrad CrCFL s p) ↔
      q = offset domain rootCount gStar Cgrad CrCFL s := by
  constructor
  · intro hq
    exact (Classical.choose_spec
      (wellDefined domain rootCount gStar Cgrad CrCFL s)).2 q hq
  · intro hq
    subst q
    exact (Classical.choose_spec
      (wellDefined domain rootCount gStar Cgrad CrCFL s)).1

end SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider
