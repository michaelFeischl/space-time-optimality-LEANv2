module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorOffsetCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformGenerationMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefines
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimUniformFloorMeshWellDefined

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- The first uniform refinement of the fixed base generation exists uniquely
as a physical one-dimensional forest mesh. -/
theorem meshWellDefined
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) :
    ∃! N : OneDimForestMesh domain rootCount,
      let maxSq : OneDimForestMesh domain rootCount → ℝ := fun M =>
        (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0
      ∃ q : ℕ,
        N = oneDimUniformGenerationMesh domain rootCount (gStar + q) ∧
        N.cells ≠ [] ∧
        (oneDimUniformGenerationMesh domain rootCount gStar).Refines N ∧
        maxSq N ≤ CrCFL.val * s.val / Cgrad.val ∧
        (∀ p < q,
          ¬ maxSq (oneDimUniformGenerationMesh domain rootCount (gStar + p)) ≤
            CrCFL.val * s.val / Cgrad.val) :=

by exact SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider.meshWellDefined

end SpaceTimeOptimality.Optimality.OneDimUniformFloor

