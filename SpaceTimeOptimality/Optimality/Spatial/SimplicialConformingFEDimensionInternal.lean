module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBConformingFESubmodule
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwisePolynomialFESpaceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBConformingFESpace
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CoverageInternal
public import SpaceTimeOptimality.Optimality.Spatial.HDConformingLeafMeshInternal
public import Mathlib.Analysis.Convex.Topology

/-! Physical finite elements on the actual leaf cells of the planar and
higher-dimensional simplicial meshes used in the heat model. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω₂ : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω₂ : Set NVBPlane) r}

theorem planeNVBConformingFESubmodule_coe_internal (p : {q : ℕ // 1 ≤ q})
    (M : PlaneNVBMeshV2 (Ω₂ : Set NVBPlane) r a) :
    (planeNVBConformingFESubmoduleInternal p M : Set _) = planeNVBConformingFESpace p M := by
  ext u
  change u ∈ heatCellwiseFESubmoduleInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω₂ p M.val.cells.get ↔
    u ∈ planeNVBConformingFESpace p M
  rw [mem_heatCellwiseFESubmodule_internal]
  constructor
  · intro h C hC
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

theorem planeNVBConformingFESubmodule_finiteDimensional_internal (p : {q : ℕ // 1 ≤ q})
    (M : PlaneNVBMeshV2 (Ω₂ : Set NVBPlane) r a) :
    FiniteDimensional ℝ (planeNVBConformingFESubmoduleInternal p M) := by
  apply heatCellwiseFESubmodule_finiteDimensional_internal
  · intro i
    have hi := List.get_mem M.val.cells i
    change _ ∈ List.map _ M.val.leafNodes at hi
    obtain ⟨node,_,he⟩ := List.mem_map.mp hi
    rw [← he]
    exact (a.nodeTriangle node).triangle.isClosed_closedInterior.measurableSet
  · intro x hx
    have hc : x ∈ ⋃ C ∈ M.val.cells, C := M.val.cells_cover.symm ▸ subset_closure hx
    obtain ⟨C,hC,hxC⟩ := mem_iUnion₂.mp hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hC
    exact mem_iUnion.mpr ⟨i,hxC⟩

/-- The higher-dimensional trial coefficient space consists of the
physical H₀¹ elements polynomial on every selected tagged simplex. -/
noncomputable def hdConformingFESubmoduleInternal {n : {d : ℕ // 0 < d}} {Ω : Opens (HDPoint n.val)}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))} (p : {q : ℕ // 1 ≤ q}) (M : HDRawForestMesh F) :
    Submodule ℝ (SpatialH10 n Ω) :=
  heatCellwiseFESubmoduleInternal n Ω p (fun q : M.leafNodes => (F.evalNode q.val).simplex.closedInterior)

theorem hdConformingFESubmodule_finiteDimensional_internal {n : {d : ℕ // 0 < d}} {Ω : Opens (HDPoint n.val)}
    {F : HDInitial n.val r (Ω : Set (HDPoint n.val))} (p : {q : ℕ // 1 ≤ q}) (M : HDRawForestMesh F)
    (hM : M.IsConforming) : FiniteDimensional ℝ (hdConformingFESubmoduleInternal (n:=n) p M) := by
  apply heatCellwiseFESubmodule_finiteDimensional_internal
  · intro q
    exact (F.evalNode q.val).simplex.isClosed_closedInterior.measurableSet
  · intro x hx
    have hc : x ∈ ⋃ q ∈ M.leafNodes, (F.evalNode q).simplex.closedInterior := hM.1.symm ▸ subset_closure hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hc
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩

end SpaceTimeOptimality.Optimality
