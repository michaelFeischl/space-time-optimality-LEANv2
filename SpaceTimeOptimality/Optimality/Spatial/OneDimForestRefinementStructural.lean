module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMesh
public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeLattice
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTreeMeetAnchor

public section

namespace SpaceTimeOptimality.Optimality

/-- Pointwise expansion of every common-root midpoint tree. -/
@[expose] def OneDimForestMesh.StructurallyRefines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) : Prop :=
  ∀ root, OneDimTreeRefines (M.refinement root) (N.refinement root)

/-- Pointwise common refinement of the root trees. -/
@[expose] def OneDimForestMesh.treeJoin
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    OneDimForestMesh domain rootCount :=
  ⟨fun root => OneDimTreeRefines.join (M.refinement root) (N.refinement root)⟩

theorem OneDimForestMesh.structurallyRefines_refl
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : M.StructurallyRefines M := by
  intro root
  exact OneDimTreeRefines.refl _

theorem OneDimForestMesh.structurallyRefines_trans
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N P : OneDimForestMesh domain rootCount}
    (hMN : M.StructurallyRefines N) (hNP : N.StructurallyRefines P) :
    M.StructurallyRefines P := by
  intro root
  exact OneDimTreeRefines.trans (hMN root) (hNP root)

theorem OneDimForestMesh.structurallyRefines_antisymm
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N : OneDimForestMesh domain rootCount}
    (hMN : M.StructurallyRefines N) (hNM : N.StructurallyRefines M) :
    M = N := by
  cases M with
  | mk f =>
      cases N with
      | mk g =>
          congr 1
          funext root
          exact OneDimTreeRefines.antisymm (hMN root) (hNM root)

theorem OneDimForestMesh.structurallyRefines_treeJoin_left
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    M.StructurallyRefines (M.treeJoin N) := by
  intro root
  exact OneDimTreeRefines.le_join_left _ _

theorem OneDimForestMesh.structurallyRefines_treeJoin_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    N.StructurallyRefines (M.treeJoin N) := by
  intro root
  exact OneDimTreeRefines.le_join_right _ _

theorem OneDimForestMesh.treeJoin_least
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N P : OneDimForestMesh domain rootCount}
    (hMP : M.StructurallyRefines P) (hNP : N.StructurallyRefines P) :
    (M.treeJoin N).StructurallyRefines P := by
  intro root
  exact OneDimTreeRefines.join_least (hMP root) (hNP root)

theorem OneDimForestMesh.structurallyRefines_treeMeet_left
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    (M.treeMeet N).StructurallyRefines M := by
  intro root
  exact OneDimTreeRefines.meet_le_left _ _

theorem OneDimForestMesh.structurallyRefines_treeMeet_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount) :
    (M.treeMeet N).StructurallyRefines N := by
  intro root
  exact OneDimTreeRefines.meet_le_right _ _

theorem OneDimForestMesh.treeMeet_greatest
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {M N P : OneDimForestMesh domain rootCount}
    (hPM : P.StructurallyRefines M) (hPN : P.StructurallyRefines N) :
    P.StructurallyRefines (M.treeMeet N) := by
  intro root
  exact OneDimTreeRefines.meet_greatest (hPM root) (hPN root)

end SpaceTimeOptimality.Optimality
