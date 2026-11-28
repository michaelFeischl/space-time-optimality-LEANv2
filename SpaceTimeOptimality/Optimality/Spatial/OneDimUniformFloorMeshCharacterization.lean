module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefines
import SpaceTimeOptimality.Optimality.Spatial.Providers.OneDimUniformFloorMeshCharacterization

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- A mesh is the selected first uniform floor precisely when it satisfies the
source's physical-cell diameter bound and every earlier uniform generation fails it. -/
theorem mesh_iff_firstPhysicalFloor
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t})
    (N : OneDimForestMesh domain rootCount) :
    let maxSq : OneDimForestMesh domain rootCount → ℝ := fun M =>
      (M.cells.map fun c => (Metric.diam c.oneDimClosedCell) ^ 2).foldl max 0
    (∃ q : ℕ,
      N = oneDimUniformGenerationMesh domain rootCount (gStar + q) ∧
      N.cells ≠ [] ∧
      (oneDimUniformGenerationMesh domain rootCount gStar).Refines N ∧
      maxSq N ≤ CrCFL.val * s.val / Cgrad.val ∧
      (∀ p < q,
        ¬ maxSq (oneDimUniformGenerationMesh domain rootCount (gStar + p)) ≤
          CrCFL.val * s.val / Cgrad.val)) ↔
      N = mesh domain rootCount gStar Cgrad CrCFL s :=

by exact SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider.mesh_iff_firstPhysicalFloor

end SpaceTimeOptimality.Optimality.OneDimUniformFloor

