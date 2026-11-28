module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffsetCharacterization

/-! The physical uniform spatial floor at CrCFL times duration divided by Cgrad. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBInitialV2

/-- The first full uniform refinement meeting the positive physical slab threshold. -/
noncomputable def slabFloor
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (duration : {s : ℝ // 0 < s}) : PlaneNVBMeshV2 Ω r a :=
  let d : {d : ℝ // 0 < d} :=
    ⟨Cr.val * duration.val / Cg.val,
      div_pos (mul_pos Cr.property duration.property) (zero_lt_one.trans_le Cg.property)⟩
  PlaneNVBMeshV2.fullGeneration a (gStar + a.uniformFloorOffset gStar d)

end SpaceTimeOptimality.Optimality.PlaneNVBInitialV2
