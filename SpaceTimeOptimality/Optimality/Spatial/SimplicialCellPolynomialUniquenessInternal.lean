module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialUniquenessInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialConformingFEDimensionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2GeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.HDInitialConformingMeshInternal

/-! The polynomial witness of a physical FE function is unique on every
actual full-dimensional planar or higher-dimensional leaf simplex. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- A planar NVB leaf cell has nonempty topological interior contained in
the source domain. No mesh regularity or polynomial premise is added. -/
theorem PlaneNVBMeshV2.cell_interior_nonempty_subset_domain_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes) :
    (interior (a.nodeTriangle node).triangle.closedInterior).Nonempty ∧
    interior (a.nodeTriangle node).triangle.closedInterior ⊆ (Ω : Set NVBPlane) := by
  constructor
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((a.nodeTriangle node).triangle.affineSpan_eq_top (by simp [NVBPlane]))
  · have hcell : (a.nodeTriangle node).triangle.closedInterior ⊆
        ⋃ i : Fin r, (a.val i).triangle.closedInterior := by
      rw [a.closed_root_cells_eq_closure_domain]
      rw [← M.val.leafNodes_closed_cells_cover]
      exact subset_iUnion_of_subset node (subset_iUnion_of_subset hnode Subset.rfl)
    exact (interior_mono hcell).trans_eq a.property.2.1.symm

/-- The degree-bounded polynomial value-germ map is injective on every
actual planar leaf cell. -/
theorem PlaneNVBMeshV2.cellPolynomialValueGerm_injective_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes) :
    Function.Injective (heatCellPolynomialValueGermInternal ⟨2, by decide⟩ Ω p
      (a.nodeTriangle node).triangle.closedInterior) := by
  obtain ⟨hne,hsub⟩ := M.cell_interior_nonempty_subset_domain_internal node hnode
  exact heatCellPolynomialValueGerm_injective_of_interior_internal
    ⟨2, by decide⟩ Ω p _ hsub hne

/-- A planar FE member has exactly one degree-bounded polynomial value
class on each actual selected physical triangle. -/
theorem PlaneNVBMeshV2.cellPolynomialWitness_existsUnique_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q}) (u : SpatialH10 ⟨2, by decide⟩ Ω)
    (hu : u ∈ planeNVBConformingFESpace p M)
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes) :
    ∃! q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.val,
      heatCellPolynomialValueGermInternal ⟨2, by decide⟩ Ω p
          (a.nodeTriangle node).triangle.closedInterior q =
        heatCellSobolevValueGermInternal ⟨2, by decide⟩ Ω
          (a.nodeTriangle node).triangle.closedInterior u := by
  obtain ⟨hne,hsub⟩ := M.cell_interior_nonempty_subset_domain_internal node hnode
  apply heatCellPolynomialWitness_existsUnique_of_interior_internal
    ⟨2, by decide⟩ Ω p _ hsub hne u
  apply hu
  change (a.nodeTriangle node).triangle.closedInterior ∈
    List.map (fun nd => (a.nodeTriangle nd).triangle.closedInterior) M.val.leafNodes
  exact List.mem_map.mpr ⟨node,hnode,rfl⟩

/-- A higher-dimensional tagged forest leaf has nonempty topological
interior contained in the source domain. -/
theorem HDConformingLeafMesh.cell_interior_nonempty_subset_domain_internal
    {n : {d : ℕ // 0 < d}} {r : ℕ} {Ω : Opens (HDPoint n.val)}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))}
    (M : HDConformingLeafMesh F)
    (node : HDNode r) (hnode : node ∈ M.val.leafNodes) :
    (interior (F.evalNode node).simplex.closedInterior).Nonempty ∧
    interior (F.evalNode node).simplex.closedInterior ⊆ (Ω : Set (HDPoint n.val)) := by
  constructor
  · rw [← Affine.Simplex.convexHull_eq_closedInterior]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((F.evalNode node).simplex.affineSpan_eq_top (by simp [HDPoint]))
  · have hcell : (F.evalNode node).simplex.closedInterior ⊆
        ⋃ i : Fin r, (F.val i).simplex.closedInterior := by
      rw [F.rootCells_eq_closure]
      rw [← M.property.1]
      exact subset_iUnion_of_subset node (subset_iUnion_of_subset hnode Subset.rfl)
    obtain ⟨_, _, _, _, hΩ, _, _⟩ := F.property
    exact (interior_mono hcell).trans_eq hΩ.symm

/-- The degree-bounded polynomial value-germ map is injective on every
actual higher-dimensional tagged leaf cell. -/
theorem HDConformingLeafMesh.cellPolynomialValueGerm_injective_internal
    {n : {d : ℕ // 0 < d}} {r : ℕ} {Ω : Opens (HDPoint n.val)}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))}
    (M : HDConformingLeafMesh F) (p : {q : ℕ // 1 ≤ q})
    (node : HDNode r) (hnode : node ∈ M.val.leafNodes) :
    Function.Injective (heatCellPolynomialValueGermInternal n Ω p
      (F.evalNode node).simplex.closedInterior) := by
  obtain ⟨hne,hsub⟩ := M.cell_interior_nonempty_subset_domain_internal node hnode
  exact heatCellPolynomialValueGerm_injective_of_interior_internal n Ω p _ hsub hne

/-- A higher-dimensional FE member has exactly one degree-bounded polynomial
value class on each actual selected tagged simplex. -/
theorem HDConformingLeafMesh.cellPolynomialWitness_existsUnique_internal
    {n : {d : ℕ // 0 < d}} {r : ℕ} {Ω : Opens (HDPoint n.val)}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))}
    (M : HDConformingLeafMesh F) (p : {q : ℕ // 1 ≤ q})
    (u : SpatialH10 n Ω)
    (hu : u ∈ hdConformingFESubmoduleInternal (n := n) p M.val)
    (node : HDNode r) (hnode : node ∈ M.val.leafNodes) :
    ∃! q : MvPolynomial.restrictTotalDegree (Fin n.val) ℝ p.val,
      heatCellPolynomialValueGermInternal n Ω p
          (F.evalNode node).simplex.closedInterior q =
        heatCellSobolevValueGermInternal n Ω
          (F.evalNode node).simplex.closedInterior u := by
  obtain ⟨hne,hsub⟩ := M.cell_interior_nonempty_subset_domain_internal node hnode
  apply heatCellPolynomialWitness_existsUnique_of_interior_internal n Ω p _ hsub hne u
  have hu' := (mem_heatCellwiseFESubmodule_internal n Ω p
    (fun q : M.val.leafNodes => (F.evalNode q.val).simplex.closedInterior) u).mp hu
  exact hu' ⟨node,hnode⟩

end SpaceTimeOptimality.Optimality
