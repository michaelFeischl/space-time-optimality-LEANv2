module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesStructural
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinementCount

public section

namespace SpaceTimeOptimality.Optimality

/-- Physical midpoint refinement is reflexive on the fixed one-dimensional forest. -/
theorem OneDimForestMesh.refines_refl
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : M.Refines M :=
  (M.refines_iff_structurallyRefines M).mpr M.structurallyRefines_refl

/-- Physical midpoint refinement is transitive. -/
theorem OneDimForestMesh.refines_trans
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N P : OneDimForestMesh domain rootCount}
    (hMN : M.Refines N) (hNP : N.Refines P) : M.Refines P := by
  apply (M.refines_iff_structurallyRefines P).mpr
  exact OneDimForestMesh.structurallyRefines_trans
    ((M.refines_iff_structurallyRefines N).mp hMN)
    ((N.refines_iff_structurallyRefines P).mp hNP)

/-- Mutual physical midpoint refinement identifies the two forest meshes. -/
theorem OneDimForestMesh.refines_antisymm
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N : OneDimForestMesh domain rootCount}
    (hMN : M.Refines N) (hNM : N.Refines M) : M = N :=
  OneDimForestMesh.structurallyRefines_antisymm
    ((M.refines_iff_structurallyRefines N).mp hMN)
    ((N.refines_iff_structurallyRefines M).mp hNM)

/-- Each operand physically refines into the pointwise tree join. -/
theorem OneDimForestMesh.refines_treeJoin_left
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    M.Refines (M.treeJoin N) :=
  (M.refines_iff_structurallyRefines (M.treeJoin N)).mpr
    (M.structurallyRefines_treeJoin_left N)

theorem OneDimForestMesh.refines_treeJoin_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    N.Refines (M.treeJoin N) :=
  (N.refines_iff_structurallyRefines (M.treeJoin N)).mpr
    (M.structurallyRefines_treeJoin_right N)

/-- The tree join is the least common refinement for physical cell containment. -/
theorem OneDimForestMesh.refines_treeJoin_least
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N P : OneDimForestMesh domain rootCount}
    (hMP : M.Refines P) (hNP : N.Refines P) :
    (M.treeJoin N).Refines P := by
  apply ((M.treeJoin N).refines_iff_structurallyRefines P).mpr
  exact OneDimForestMesh.treeJoin_least
    ((M.refines_iff_structurallyRefines P).mp hMP)
    ((N.refines_iff_structurallyRefines P).mp hNP)

/-- The pointwise tree meet physically coarsens each operand. -/
theorem OneDimForestMesh.refines_treeMeet_left
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    (M.treeMeet N).Refines M :=
  ((M.treeMeet N).refines_iff_structurallyRefines M).mpr
    (M.structurallyRefines_treeMeet_left N)

theorem OneDimForestMesh.refines_treeMeet_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    (M.treeMeet N).Refines N :=
  ((M.treeMeet N).refines_iff_structurallyRefines N).mpr
    (M.structurallyRefines_treeMeet_right N)

/-- The tree meet is the greatest common coarsening for physical cell containment. -/
theorem OneDimForestMesh.refines_treeMeet_greatest
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N P : OneDimForestMesh domain rootCount}
    (hPM : P.Refines M) (hPN : P.Refines N) :
    P.Refines (M.treeMeet N) := by
  apply (P.refines_iff_structurallyRefines (M.treeMeet N)).mpr
  exact OneDimForestMesh.treeMeet_greatest
    ((P.refines_iff_structurallyRefines M).mp hPM)
    ((P.refines_iff_structurallyRefines N).mp hPN)

/-- Physical midpoint refinement cannot decrease the physical leaf-cell count. -/
theorem OneDimForestMesh.cells_length_le_of_refines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N : OneDimForestMesh domain rootCount}
    (hMN : M.Refines N) : M.cells.length ≤ N.cells.length :=
  OneDimForestMesh.cells_length_le_of_structurallyRefines
    ((M.refines_iff_structurallyRefines N).mp hMN)

end SpaceTimeOptimality.Optimality
