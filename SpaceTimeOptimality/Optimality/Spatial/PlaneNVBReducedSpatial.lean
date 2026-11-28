module

public import SpaceTimeOptimality.Optimality.Semantics.TimePartition
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningCharacterizationV2

/-! The manuscript's reduced outgoing planar mesh, including its final-slab case. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- Physical reduced outgoing mesh on each slab in the planar model. -/
noncomputable def planeNVBReducedSpatialInternal (M : Fin I.slabCount → Mesh) (i : Fin I.slabCount) : Mesh :=
  if h : i.val+1 < I.slabCount then (M i).commonCoarsening (M ⟨i.val+1,h⟩) else M i

end SpaceTimeOptimality.Optimality
