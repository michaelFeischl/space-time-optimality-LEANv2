module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialConformingFEDimensionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabSolveInternal

/-! The selected physical heat slab equations on planar NVB triangles
and on higher-dimensional tagged simplices, with the reduced outgoing space. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- Refining the physical cells preserves the exact total-degree polynomial
condition and the global zero-boundary Sobolev value. -/
theorem heatCellwiseFESubmodule_mono_of_cell_cover_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val))) (p : {d : ℕ // 1 ≤ d})
    {ι κ : Type*} (coarse : ι → Set (EuclideanSpace ℝ (Fin n.val)))
    (fine : κ → Set (EuclideanSpace ℝ (Fin n.val))) (h : ∀ i, ∃ j, fine i ⊆ coarse j) :
    heatCellwiseFESubmoduleInternal n Ω p coarse ≤ heatCellwiseFESubmoduleInternal n Ω p fine := by
  intro u hu
  rw [mem_heatCellwiseFESubmodule_internal] at hu ⊢
  intro i
  obtain ⟨j,hj⟩ := h i
  obtain ⟨q,hq,hval⟩ := hu j
  exact ⟨q,hq,ae_mono (Measure.restrict_mono_set _ hj) hval⟩

/-- The genuine projected-load equation on a slab with active and reduced
conforming triangular meshes from the same NVB forest. -/
theorem planeNVB_projectedSlab_existsUnique_internal {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (p : {q : ℕ // 1 ≤ q}) (M D : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (href : ∀ C ∈ M.val.cells, ∃ B ∈ D.val.cells, C ⊆ B)
    (x : SpatialH10 ⟨2,by decide⟩ Ω) (hx : x ∈ planeNVBConformingFESpace p M)
    (f : Lp (SpatialL2 ⟨2,by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedSlabEquationInternal ⟨2,by decide⟩ Ω I i j
      (planeNVBConformingFESubmoduleInternal p M) (planeNVBConformingFESubmoduleInternal p D) x f P := by
  apply heatPhysicalProjectedSlab_existsUnique_internal _ _ _ _ _ _ _
    (planeNVBConformingFESubmodule_finiteDimensional_internal p M)
  · apply heatCellwiseFESubmodule_mono_of_cell_cover_internal
    intro l
    obtain ⟨B,hB,hsub⟩ := href _ (List.get_mem M.val.cells l)
    obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hB
    exact ⟨b,hsub⟩
  · exact (Set.ext_iff.mp (planeNVBConformingFESubmodule_coe_internal p M) x).mpr hx

/-- The same physical equation on higher-dimensional tagged meshes, using
the actual conforming active leaf forest and actual outgoing simplices. -/
theorem hd_projectedSlab_existsUnique_internal {n : {d : ℕ // 0 < d}} {Ω : Opens (HDPoint n.val)} {r : ℕ}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))}
    [Fact (Bornology.IsBounded (Ω : Set (HDPoint n.val)))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (p : {q : ℕ // 1 ≤ q}) (M D : HDRawForestMesh F) (hM : M.IsConforming)
    (href : ∀ q ∈ M.leafNodes, ∃ b ∈ D.leafNodes,
      (F.evalNode q).simplex.closedInterior ⊆ (F.evalNode b).simplex.closedInterior)
    (x : SpatialH10 n Ω) (hx : x ∈ hdConformingFESubmoduleInternal (n:=n) p M)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedSlabEquationInternal n Ω I i j
      (hdConformingFESubmoduleInternal (n:=n) p M) (hdConformingFESubmoduleInternal (n:=n) p D) x f P := by
  apply heatPhysicalProjectedSlab_existsUnique_internal _ _ _ _ _ _ _
    (hdConformingFESubmodule_finiteDimensional_internal p M hM)
  · apply heatCellwiseFESubmodule_mono_of_cell_cover_internal
    intro l
    obtain ⟨b,hb,hsub⟩ := href l.val l.property
    exact ⟨⟨b,hb⟩,hsub⟩
  · exact hx

end SpaceTimeOptimality.Optimality
