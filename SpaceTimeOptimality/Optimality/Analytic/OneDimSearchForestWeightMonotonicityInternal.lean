module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellContainment
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedCellGeometryInternal

/-! Physical leaf sums of a midpoint-subadditive error decrease on every
spatial refinement of a finite interval forest. -/

public section

open Set Classical

namespace SpaceTimeOptimality.Optimality

private noncomputable def treeMass (w : SpatialInterval → ℝ) (A : BinaryTree Unit) (t : SpatialInterval) :=
  (((OneDimForestMesh.cells.leafPaths A).map t.dyadicDescendant).map w).sum

private theorem treeMass_node (w : SpatialInterval → ℝ) (A B : BinaryTree Unit) (t : SpatialInterval) :
    treeMass w (.node () A B) t=treeMass w A (t.midpointChild false)+treeMass w B (t.midpointChild true) := by
  have split (b : Bool) (ls : List (List Bool)) :
      (ls.map (b::·)).map t.dyadicDescendant=ls.map (t.midpointChild b).dyadicDescendant := by
    simp only [List.map_map]
    rfl
  simp only [treeMass,OneDimForestMesh.cells.leafPaths,List.map_append,split,List.sum_append]

private theorem treeMass_leaf (w : SpatialInterval → ℝ) (t : SpatialInterval) : treeMass w .nil t=w t := by
  simp [treeMass,OneDimForestMesh.cells.leafPaths,SpatialInterval.dyadicDescendant]

/-- Subadditivity is required only on spatial cells contained in the
original physical interval. It can be applied to arbitrary nonuniform
forests with common roots. -/
theorem OneDimForestMesh.searchWeight_sum_mono_internal {domain : SpatialInterval}
    {roots : {n : ℕ // 0<n}} {M N : OneDimForestMesh domain roots} (href : M.Refines N)
    (w : SpatialInterval → ℝ)
    (hsub : ∀ t : SpatialInterval, t.oneDimClosedCell⊆domain.oneDimClosedCell →
      w (t.midpointChild false)+w (t.midpointChild true)≤w t) :
    (∑ c∈N.cells.toFinset,w c) ≤ ∑ c∈M.cells.toFinset,w c := by
  classical
  have sub {t : SpatialInterval} (ht : t.oneDimClosedCell⊆domain.oneDimClosedCell) (b : Bool) :
      (t.midpointChild b).oneDimClosedCell⊆domain.oneDimClosedCell := by
    apply Set.Subset.trans _ ht
    exact ((t.midpointChild b).oneDimClosedCell_subset_iff_endpoints t).mpr (t.midpointChild_inside b)
  have leaf (A : BinaryTree Unit) (t : SpatialInterval) (ht : t.oneDimClosedCell⊆domain.oneDimClosedCell) :
      treeMass w A t≤w t := by
    induction A generalizing t with
    | nil => exact (treeMass_leaf w t).le
    | node a L R hl hr =>
      cases a
      rw [treeMass_node]
      exact (add_le_add (hl _ (sub ht false)) (hr _ (sub ht true))).trans (hsub t ht)
  have comp {A B : BinaryTree Unit} (hab : OneDimTreeRefines A B) (t : SpatialInterval)
      (ht : t.oneDimClosedCell⊆domain.oneDimClosedCell) : treeMass w B t≤treeMass w A t := by
    induction hab generalizing t with
    | leaf B => rw [treeMass_leaf]; exact leaf B t ht
    | node hL hR hl hr =>
      rw [treeMass_node,treeMass_node]
      exact add_le_add (hl _ (sub ht false)) (hr _ (sub ht true))
  rw [List.sum_toFinset _ N.cells_nodup,List.sum_toFinset _ M.cells_nodup]
  let mass (F : OneDimForestMesh domain roots) (ls : List (Fin roots.val)) :=
    ((ls.flatMap fun r => (OneDimForestMesh.cells.leafPaths (F.refinement r)).map
      (domain.uniformRoot roots r).dyadicDescendant).map w).sum
  have hall (ls : List (Fin roots.val)) : mass N ls≤mass M ls := by
    induction ls with
    | nil => exact le_rfl
    | cons r rs ih =>
      have hroot := ((domain.uniformRoot roots r).oneDimClosedCell_subset_iff_endpoints domain).mpr (domain.uniformRoot_inside roots r)
      simp only [mass,List.flatMap_cons,List.map_append,List.sum_append]
      exact add_le_add (comp ((M.refines_iff_structurallyRefines N).mp href r) _ hroot) ih
  exact hall (List.finRange roots.val)

end SpaceTimeOptimality.Optimality
