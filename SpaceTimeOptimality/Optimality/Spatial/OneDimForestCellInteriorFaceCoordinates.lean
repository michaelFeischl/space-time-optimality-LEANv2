module
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestInteriorFaceCoordinates
@[expose] public section
namespace SpaceTimeOptimality.Optimality
noncomputable def OneDimForestMesh.cellInteriorFaceCoordinates
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (T : {c : SpatialInterval // c ∈ M.cells}) : Finset ℝ := by
  classical
  exact ({T.val.left, T.val.right} : Finset ℝ).filter
    (fun x => domain.left < x ∧ x < domain.right)
end SpaceTimeOptimality.Optimality
