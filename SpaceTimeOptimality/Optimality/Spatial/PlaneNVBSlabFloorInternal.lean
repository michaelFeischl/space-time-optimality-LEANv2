module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorBudgetInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties

/-! The physical uniform floor at CrCFL |I| / Cgrad supplies the spatial
diameter premise in the three-neighbor realization. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace Metric

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

noncomputable def PlaneNVBInitialV2.slabFloorInternal (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (s : {x : ℝ // 0<x}) :
    PlaneNVBMeshV2 (Ω : Set NVBPlane) r a :=
  let d : {x : ℝ // 0<x} := ⟨Cr.val*s.val/Cg.val,
    div_pos (mul_pos Cr.property s.property) (zero_lt_one.trans_le Cg.property)⟩
  PlaneNVBMeshV2.fullGeneration a (gStar+a.uniformFloorOffsetInternal gStar d)

theorem PlaneNVBMeshV2.diam_le_of_refinement_internal (F M : Mesh)
    (hFM : Relation.ReflTransGen FixedPatchStep F M) (d : ℝ)
    (hF : ∀ c∈F.val.cells,diam c^2≤d) :
    ∀ c∈M.val.cells,diam c^2≤d := by
  intro c hc
  obtain ⟨b,hb,sub⟩ := planeNVB_cell_cover_of_history_inclusion_internal F M
    ((fixedPatchReachable_iff_history_internal _ _).mp hFM) c hc
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
  exact (pow_le_pow_left₀ diam_nonneg (diam_mono sub (a.nodeTriangle z).triangle.isCompact_closedInterior.isBounded) 2).trans (hF _ hb)

theorem PlaneNVBMeshV2.diam_le_of_slabFloor_internal (M : Mesh) (gStar : ℕ)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (s : {x : ℝ // 0<x})
    (refines : Relation.ReflTransGen FixedPatchStep (a.slabFloorInternal gStar Cg Cr s) M) :
    ∀ c∈M.val.cells,diam c^2≤Cr.val*s.val := by
  let d : {x : ℝ // 0<x} := ⟨Cr.val*s.val/Cg.val,
    div_pos (mul_pos Cr.property s.property) (zero_lt_one.trans_le Cg.property)⟩
  apply PlaneNVBMeshV2.diam_le_of_refinement_internal _ _ refines
  intro c hc
  exact ((a.uniformFloorOffset_spec_internal gStar d).1 _ hc).trans
    (div_le_self (mul_nonneg Cr.property.le s.property.le) Cg.property)

theorem PlaneNVBSpaceTimeMeshV2.neighborOverlay_admissible_of_slabFloors_internal (M : SpaceTime)
    (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hg : M.time.IsForwardGraded Cg)
    (h : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
      (a.slabFloorInternal gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩) (M.spatial i)) :
    M.neighborOverlayInternal.IsAdmissibleInternal Cg Cr :=
  M.neighborOverlay_admissible_internal Cg Cr hg fun i => (M.spatial i).diam_le_of_slabFloor_internal gStar Cg Cr
    ⟨M.time.slabLength i,M.time.slabLength_pos i⟩ (h i)

/-- Every active triangle of an admissible comparison mesh inherits the
outgoing reduced-mesh diameter bound, also on the final slab. -/
theorem PlaneNVBSpaceTimeMeshV2.active_diam_le_of_admissible_internal (Q : SpaceTime)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (h : Q.IsAdmissibleInternal Cg Cr) (i) :
    ∀ c∈(Q.spatial i).val.cells,diam c^2≤Cr.val*Q.time.slabLength i := by
  apply PlaneNVBMeshV2.diam_le_of_refinement_internal (planeNVBReducedSpatialInternal Q.time Q.spatial i) _ _ _ (h.2 i)
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
  intro z hz
  unfold planeNVBReducedSpatialInternal at hz
  split_ifs at hz with hs
  · exact (((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mp hz).1
  · exact hz

end SpaceTimeOptimality.Optimality
