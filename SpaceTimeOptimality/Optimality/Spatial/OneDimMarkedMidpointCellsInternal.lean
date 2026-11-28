module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import Mathlib.Data.List.Basic

/-! Simultaneous midpoint bisection of exactly the requested old physical
leaves in a common one-dimensional forest. -/

public section

namespace SpaceTimeOptimality.Optimality

private noncomputable def markedMidpointTree (T : BinaryTree Unit) (I : SpatialInterval)
    (M : Set SpatialInterval) : BinaryTree Unit := by
  classical
  exact match T with
  | .nil => if I ∈ M then .node () .nil .nil else .nil
  | .node _ l r => .node () (markedMidpointTree l (I.midpointChild false) M)
      (markedMidpointTree r (I.midpointChild true) M)

private theorem markedMidpointTree_refines (T : BinaryTree Unit) (I : SpatialInterval) (M : Set SpatialInterval) :
    OneDimTreeRefines T (markedMidpointTree T I M) := by
  induction T generalizing I with
  | nil => exact .leaf _
  | node v l r hl hr =>
    cases v
    exact .node (hl _) (hr _)

/-- The forest obtained by splitting the requested old physical cells once.
Requests that are already non-leaves never create extra splits. -/
noncomputable def OneDimForestMesh.splitMarkedCellsInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (M : Set SpatialInterval) : OneDimForestMesh domain roots :=
  ⟨fun r => markedMidpointTree (N.refinement r) (domain.uniformRoot roots r) M⟩

theorem OneDimForestMesh.refines_splitMarkedCellsInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (M : Set SpatialInterval) : N.Refines (N.splitMarkedCellsInternal M) := by
  apply (N.refines_iff_structurallyRefines _).2
  exact fun r => markedMidpointTree_refines _ _ _

private theorem markedMidpointTree_mono {A B : BinaryTree Unit} (href : OneDimTreeRefines A B)
    (I : SpatialInterval) {M N : Set SpatialInterval} (hMN : M ⊆ N) :
    OneDimTreeRefines (markedMidpointTree A I M) (markedMidpointTree B I N) := by
  classical
  induction href generalizing I with
  | leaf B =>
    by_cases h : I ∈ M
    · cases B with
      | nil => simp only [markedMidpointTree, ite_eq_left h,ite_eq_left (hMN h)]; exact .refl _
      | node v l r =>
        simp only [markedMidpointTree,ite_eq_left h]
        exact .node (.leaf _) (.leaf _)
    · simp only [markedMidpointTree,ite_eq_right h]
      exact .leaf _
  | node _ _ hl hr => exact .node (hl _) (hr _)

/-- Marking additional requests on a finer mesh preserves all bisections
requested on a coarser mesh, including requests already satisfied there. -/
theorem OneDimForestMesh.splitMarkedCellsInternal_mono
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    {A B : OneDimForestMesh domain roots} (href : A.Refines B)
    {M N : Set SpatialInterval} (hMN : M ⊆ N) :
    (A.splitMarkedCellsInternal M).Refines (B.splitMarkedCellsInternal N) := by
  apply ((A.splitMarkedCellsInternal M).refines_iff_structurallyRefines _).2
  exact fun r => markedMidpointTree_mono ((A.refines_iff_structurallyRefines B).1 href r)
    (domain.uniformRoot roots r) hMN

private theorem markedMidpointTree_cells (T : BinaryTree Unit) (I : SpatialInterval) (M : Set SpatialInterval) :
    letI := Classical.propDecidable
    ((OneDimForestMesh.cells.leafPaths (markedMidpointTree T I M)).map I.dyadicDescendant) =
      ((OneDimForestMesh.cells.leafPaths T).map I.dyadicDescendant).flatMap fun J =>
        if J ∈ M then [J.midpointChild false,J.midpointChild true] else [J] := by
  classical
  induction T generalizing I with
  | nil =>
    by_cases h : I ∈ M <;>
      simp [markedMidpointTree, OneDimForestMesh.cells.leafPaths,SpatialInterval.dyadicDescendant,h]
  | node u l r hl hr =>
    have hmap (b : Bool) (paths : List (List Bool)) :
        (paths.map (b :: ·)).map I.dyadicDescendant = paths.map (I.midpointChild b).dyadicDescendant := by
      simp only [List.map_map]
      rfl
    simp only [markedMidpointTree,OneDimForestMesh.cells.leafPaths,List.map_append,
      List.flatMap_append,hmap,hl _,hr _]

/-- The full physical leaf sequence contains exactly both children of
each requested old leaf and each unrequested old leaf, in mesh order. -/
theorem OneDimForestMesh.cells_splitMarkedCellsInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (M : Set SpatialInterval) :
    letI := Classical.propDecidable
    (N.splitMarkedCellsInternal M).cells = N.cells.flatMap fun J =>
      if J ∈ M then [J.midpointChild false,J.midpointChild true] else [J] := by
  classical
  unfold OneDimForestMesh.cells
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro r _
  exact markedMidpointTree_cells (N.refinement r) (domain.uniformRoot roots r) M

end SpaceTimeOptimality.Optimality
