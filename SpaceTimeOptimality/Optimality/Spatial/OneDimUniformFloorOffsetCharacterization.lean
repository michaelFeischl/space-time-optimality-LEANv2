module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffset
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimUniformFloorOffsetCharacterization

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- Exact qualification and firstness characterization of the selected offset. -/
theorem qualifies_minimal_iff_eq_offset
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) (q : ℕ) :
    (qualifies domain rootCount gStar Cgrad CrCFL s q ∧
      ∀ p < q, ¬ qualifies domain rootCount gStar Cgrad CrCFL s p) ↔
      q = offset domain rootCount gStar Cgrad CrCFL s :=

by exact SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider.qualifies_minimal_iff_eq_offset

end SpaceTimeOptimality.Optimality.OneDimUniformFloor

