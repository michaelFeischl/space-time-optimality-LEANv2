module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayAdmissibleInternal

/-! Shared endpoint forests on the physical path, including the clamped
last slab. Their FE spaces embed into the actual reduced outgoing forest. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBLocal_endpointIndices_internal {n : ℕ} (i l : Fin n) (h : i.succ=l.castSucc) :
    overlayNextIndex i=l ∧ overlayPrevIndex l=i := by
  have eqv := congrArg Fin.val h
  change i.val+1=l.val at eqv
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let t : Fin n := ⟨i.val,by omega⟩
    have hi : i=t.castSucc := Fin.ext rfl
    have hl : l=t.succ := Fin.ext eqv.symm
    rw [hi,hl]
    simp [overlayNextIndex,overlayPrevIndex]

theorem planeNVBLocal_lastEndpointIndex_internal {n : ℕ} (i : Fin n) (h : ¬i.val+1<n) :
    overlayNextIndex i=i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi : i=Fin.last n := Fin.ext (by change i.val=n; omega)
    rw [hi]
    simp [overlayNextIndex]

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}}

theorem PlaneNVBSpaceTimeMeshV2.localRightPair_reducedFE_internal (M : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (i : Fin M.time.slabCount) :
    planeNVBConformingFESubmoduleInternal p ((M.spatial i).overlay (M.spatial (overlayNextIndex i)))≤
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal M.time M.neighborOverlayInternal.spatial i) := by
  let pair := (M.spatial i).overlay (M.spatial (overlayNextIndex i))
  let U := M.neighborOverlayInternal
  have incl (z : PlaneNVBNode r) (hz : PlaneNVBTree.isInternalAt (pair.val.refinement z.root) z.path) :
      PlaneNVBTree.isInternalAt ((U.spatial i).val.refinement z.root) z.path := by
    apply ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr
    rcases ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mp hz with h|h
    · exact .inl (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr h))
    · exact .inr h
  have inc := pair.feSpace_subset_of_history_internal (planeNVBReducedSpatialInternal M.time U.spatial i) p
    (fun z hz => by
      unfold planeNVBReducedSpatialInternal
      split_ifs with hi
      · let l : Fin M.time.slabCount := ⟨i.val+1,hi⟩
        have hj : i.succ=l.castSucc := Fin.ext rfl
        obtain ⟨hnext,hprev⟩ := planeNVBLocal_endpointIndices_internal i l hj
        have he : pair=(M.spatial (overlayPrevIndex l)).overlay (M.spatial l) := by
          simp only [pair,hnext,hprev]
        have hl : PlaneNVBTree.isInternalAt (((M.spatial (overlayPrevIndex l)).overlay (M.spatial l)).val.refinement z.root) z.path := he ▸ hz
        exact ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mpr
          ⟨incl z hz,((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl hl)⟩
      · exact incl z hz)
  rw [← planeNVBConformingFESubmodule_coe_internal,← planeNVBConformingFESubmodule_coe_internal] at inc
  exact inc

end SpaceTimeOptimality.Optimality
