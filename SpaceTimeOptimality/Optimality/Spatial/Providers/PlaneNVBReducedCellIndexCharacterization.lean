/-
Copyright (c) 2026. All rights reserved.
-/
module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellIndex

public section

open TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Provider

/-- A reduced leaf contains the whole fine cell exactly when its index is the chosen one. -/
theorem planeNVBReducedCellIndex_characterization :
    ∀ {Ω : Opens NVBPlane} {r : ℕ}
      {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      {T : {t : ℝ // 0 < t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length)
      (m : Fin (planeNVBReducedSpatialInternal I M i).val.leafNodes.length),
      (a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.closedInterior ⊆
          (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get m)).triangle.closedInterior ↔
        m = planeNVBReducedCellIndexInternal I M i n := by
  intro Ω r a T I M i n m
  have h := SpaceTimeOptimality.Optimality.planeNVBReducedCell_existsUnique I M i n
  change _ ↔ m = h.choose
  constructor
  · exact h.choose_spec.2 m
  · intro hm
    rw [hm]
    exact h.choose_spec.1

end SpaceTimeOptimality.Optimality.Provider
