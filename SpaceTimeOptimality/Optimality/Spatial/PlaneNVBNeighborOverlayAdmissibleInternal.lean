module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeAdmissible

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
import Mathlib.Analysis.Convex.Topology

/-! Source time grading and reverse CFL on the physical planar overlay.
Every reduced outgoing triangle is contained in a core triangle of its slab. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem prev_succ {n : ℕ} (i : Fin n) (hi : i.val+1<n) :
    overlayPrevIndex (⟨i.val+1,hi⟩ : Fin n)=i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let j : Fin n := ⟨i.val,by omega⟩
    change overlayPrevIndex j.succ=i
    exact (show overlayPrevIndex j.succ=j.castSucc by simp [overlayPrevIndex]).trans (Fin.ext rfl)

theorem PlaneNVBSpaceTimeMeshV2.neighborOverlay_reduced_core_cover_internal (M : SpaceTime)
    (i : Fin M.time.slabCount) : ∀ c∈(planeNVBReducedSpatialInternal M.time M.neighborOverlayInternal.spatial i).val.cells,
      ∃ b∈(M.spatial i).val.cells,c⊆b := by
  let U := M.neighborOverlayInternal
  have inCore (i : Fin M.time.slabCount) (z : PlaneNVBNode r)
      (s : PlaneNVBTree.isInternalAt ((M.spatial i).val.refinement z.root) z.path) :
      PlaneNVBTree.isInternalAt ((U.spatial i).val.refinement z.root) z.path :=
    ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl
      (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr s)))
  apply planeNVB_cell_cover_of_history_inclusion_internal
  intro z hz
  unfold planeNVBReducedSpatialInternal
  split_ifs with h
  · apply ((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mpr
    refine ⟨inCore _ z hz,?_⟩
    let j : Fin M.time.slabCount := ⟨i.val+1,h⟩
    have hl : PlaneNVBTree.isInternalAt ((M.spatial (overlayPrevIndex j)).val.refinement z.root) z.path := by
      rwa [prev_succ i h]
    exact ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl
      (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl hl)))
  · exact inCore _ z hz

theorem PlaneNVBSpaceTimeMeshV2.neighborOverlay_admissible_internal (M : SpaceTime)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hgrade : M.time.IsForwardGraded Cg)
    (hcore : ∀ i,∀ b∈(M.spatial i).val.cells,Metric.diam b^2≤Cr.val*M.time.slabLength i) :
    M.neighborOverlayInternal.IsAdmissibleInternal Cg Cr := by
  refine ⟨hgrade,?_⟩
  intro i c hc
  obtain ⟨b,hb,hs⟩ := M.neighborOverlay_reduced_core_cover_internal i c hc
  have hbounded : Bornology.IsBounded b := by
    obtain ⟨node,_,rfl⟩ := List.mem_map.mp hb
    exact (a.nodeTriangle node).triangle.isCompact_closedInterior.isBounded
  exact (pow_le_pow_left₀ Metric.diam_nonneg (Metric.diam_mono hs hbounded) 2).trans (hcore i b hb)

end SpaceTimeOptimality.Optimality
