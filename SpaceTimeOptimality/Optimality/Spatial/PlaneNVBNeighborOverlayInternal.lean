module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayCellCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismsV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayCountInternal

/-! Physical prism bounds of the three-neighbor planar realization
(gen:sp-overlay-cost) for arbitrary conforming forest selections. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

private theorem clamped_neighbor_sum {n : ℕ} (f : Fin n → ℕ) :
    (∑ i,(f (overlayPrevIndex i)+f i+f (overlayNextIndex i)))=3*∑ i,f i := by
  cases n with
  | zero => simp
  | succ n =>
    have hl : (∑ i,f (overlayPrevIndex i))=f 0+∑ i : Fin n,f i.castSucc := by
      rw [Fin.sum_univ_succ]
      simp [overlayPrevIndex]
    have hr : (∑ i,f (overlayNextIndex i))=(∑ i : Fin n,f i.succ)+f (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [overlayNextIndex]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hl,hr]
    have := Fin.sum_univ_succ f
    have := Fin.sum_univ_castSucc f
    omega

namespace PlaneNVBSpaceTimeMeshV2

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} {T : {t : ℝ // 0<t}}

/-- Realized mesh from the three clamped neighboring stopping forests. -/
noncomputable def neighborOverlayInternal (M : PlaneNVBSpaceTimeMeshV2 Ω r a T) : PlaneNVBSpaceTimeMeshV2 Ω r a T :=
  ⟨M.time,fun i => ((M.spatial (overlayPrevIndex i)).overlay (M.spatial i)).overlay (M.spatial (overlayNextIndex i))⟩

theorem neighborOverlay_prismCount_bounds_internal (M : PlaneNVBSpaceTimeMeshV2 Ω r a T) :
    M.prismCount≤M.neighborOverlayInternal.prismCount ∧ M.neighborOverlayInternal.prismCount≤3*M.prismCount := by
  let f := fun i => (M.spatial i).val.cells.toFinset.card
  let u := fun i => (M.neighborOverlayInternal.spatial i).val.cells.toFinset.card
  change ((List.finRange _).map f).sum≤((List.finRange _).map u).sum ∧
    ((List.finRange _).map u).sum≤3*((List.finRange _).map f).sum
  simp only [← Fin.sum_univ_def]
  refine ⟨Finset.sum_le_sum (fun i _ => ?_),?_⟩
  · let l := M.spatial (overlayPrevIndex i)
    let c := M.spatial i
    let r' := M.spatial (overlayNextIndex i)
    exact (l.overlay_card_bounds_internal c).2.1.trans ((l.overlay c).overlay_card_bounds_internal r').1
  · rw [← clamped_neighbor_sum f]
    apply Finset.sum_le_sum
    intro i _
    exact ((((M.spatial (overlayPrevIndex i)).overlay (M.spatial i)).overlay_card_bounds_internal (M.spatial (overlayNextIndex i))).2.2).trans
      (Nat.add_le_add_right (((M.spatial (overlayPrevIndex i)).overlay_card_bounds_internal (M.spatial i)).2.2) _)

end PlaneNVBSpaceTimeMeshV2
end SpaceTimeOptimality.Optimality
