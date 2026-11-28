module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import Mathlib.Data.Finset.Image
@[expose] public section
namespace SpaceTimeOptimality.Optimality
noncomputable def OneDimForestMesh.interiorFaceCoordinates
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : Finset ℝ := by
  classical
  exact ((M.cells.toFinset.image SpatialInterval.right).filter
    fun x => domain.left < x ∧ x < domain.right)
end SpaceTimeOptimality.Optimality
