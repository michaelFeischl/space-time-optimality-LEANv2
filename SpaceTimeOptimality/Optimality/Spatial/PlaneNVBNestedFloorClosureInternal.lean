module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloorInternal

/-! Reverse-CFL completion on the proposed time slabs in the planar
nested refinement, with the current and predecessor uniform floors. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

private theorem prev_of_next {n : ℕ} (i : Fin n) (hi : i.val+1<n) :
    overlayPrevIndex (⟨i.val+1,hi⟩ : Fin n)=i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let j : Fin n := ⟨i.val,by omega⟩
    exact (show overlayPrevIndex j.succ=j.castSucc by simp [overlayPrevIndex]).trans (Fin.ext rfl)

noncomputable def nestedSlabFloorInternal (Q : SpaceTime) (Cr : {c : ℝ // 0<c}) (i : Fin Q.time.slabCount) : Mesh :=
  a.slabFloorInternal 0 ⟨1,le_rfl⟩ Cr ⟨Q.time.slabLength i,Q.time.slabLength_pos i⟩

noncomputable def nestedFloorCompletionInternal (Q : SpaceTime) (Cr : {c : ℝ // 0<c}) : SpaceTime :=
  ⟨Q.time,fun i =>
    ((Q.spatial i).overlay (Q.nestedSlabFloorInternal Cr i)).overlay
      (Q.nestedSlabFloorInternal Cr (overlayPrevIndex i))⟩

theorem nestedFloorCompletion_refines_internal (Q : SpaceTime) (Cr : {c : ℝ // 0<c}) (i : Fin Q.time.slabCount) :
    Ref (Q.spatial i) ((Q.nestedFloorCompletionInternal Cr).spatial i) := by
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
  intro z hz
  exact ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl
    (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl hz)))

theorem nestedFloorCompletion_reduced_internal (Q : SpaceTime) (Cr : {c : ℝ // 0<c}) (i : Fin Q.time.slabCount) :
    Ref (Q.nestedSlabFloorInternal Cr i) (planeNVBReducedSpatialInternal Q.time (Q.nestedFloorCompletionInternal Cr).spatial i) := by
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
  intro z hz
  have cur : PlaneNVBTree.isInternalAt (((Q.nestedFloorCompletionInternal Cr).spatial i).val.refinement z.root) z.path :=
    ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl
      (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr hz)))
  unfold planeNVBReducedSpatialInternal
  split_ifs with hs
  · let j : Fin Q.time.slabCount := ⟨i.val+1,hs⟩
    have hp : overlayPrevIndex j=i := prev_of_next i hs
    apply ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mpr
    refine ⟨cur,((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr ?_)⟩
    change PlaneNVBTree.isInternalAt ((Q.nestedSlabFloorInternal Cr (overlayPrevIndex j)).val.refinement z.root) z.path
    rwa [hp]
  · exact cur

/-- The finite construction attains the original reverse-CFL constant on
the reduced mesh at every interface. It preserves the time partition. -/
theorem nestedFloorCompletion_admissible_internal (Q : SpaceTime) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (grade : Q.time.IsForwardGraded Cg) : (Q.nestedFloorCompletionInternal Cr).IsAdmissibleInternal Cg Cr :=
  ⟨grade,fun i => PlaneNVBMeshV2.diam_le_of_slabFloor_internal _ 0 ⟨1,le_rfl⟩ Cr
    ⟨Q.time.slabLength i,Q.time.slabLength_pos i⟩ (Q.nestedFloorCompletion_reduced_internal Cr i)⟩

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
