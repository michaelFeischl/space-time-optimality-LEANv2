module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimTreeInternalPaths
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCells
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCell
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin

/-! Actual physical intervals at bisected nodes of a finite one-dimensional
midpoint forest. This is independent of the terminal leaf enumeration. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- The physical parent intervals whose root-tree nodes are genuinely
bisected in the construction of the forest. -/
@[expose] noncomputable def OneDimForestMesh.internalCells
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : Finset SpatialInterval := by
  classical
  exact (Finset.univ : Finset (Fin rootCount.val)).biUnion fun root =>
    (OneDimTreeRefines.internalPaths (M.refinement root)).image
      (domain.oneDimForestCell rootCount root)

/-- Internal physical membership is exactly a root and a path whose
recursive tree node was bisected. A terminal leaf path is never substituted
for the internal-path condition. -/
theorem OneDimForestMesh.mem_internalCells_iff
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (T : SpatialInterval) :
    T ∈ M.internalCells ↔
      ∃ root : Fin rootCount.val, ∃ path : List Bool,
        path ∈ OneDimTreeRefines.internalPaths (M.refinement root) ∧
          T = domain.oneDimForestCell rootCount root path := by
  classical
  simp only [internalCells, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨root,path,hpath,heq⟩
    exact ⟨root,path,hpath,heq.symm⟩
  · rintro ⟨root,path,hpath,heq⟩
    exact ⟨root,path,hpath,heq.symm⟩

/-- Every bisected physical parent interval is a cell inside the original
spatial domain, even though it need not be a current leaf. -/
theorem OneDimForestMesh.internalCell_subset_domain
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (T : SpatialInterval)
    (hT : T ∈ M.internalCells) :
    T.oneDimClosedCell ⊆ domain.oneDimClosedCell := by
  obtain ⟨root,path,_,rfl⟩ := (M.mem_internalCells_iff T).mp hT
  have hroot := domain.uniformRoot_inside rootCount root
  have hdesc := (domain.uniformRoot rootCount root).dyadicDescendant_inside path
  intro x hx
  exact ⟨hroot.1.trans (hdesc.1.trans hx.1),
    (hx.2.trans hdesc.2).trans hroot.2⟩

end SpaceTimeOptimality.Optimality
