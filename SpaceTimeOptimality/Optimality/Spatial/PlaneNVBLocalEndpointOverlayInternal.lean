module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalEndpointProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal

/-! The two actual consecutive-core overlays sit inside the three-neighbor
candidate forest. Their mass projections correct both physical endpoints. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

theorem PlaneNVBMeshV2.localOverlayFESubmodule_internal
    (A B : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) :
    planeNVBConformingFESubmoduleInternal p A≤planeNVBConformingFESubmoduleInternal p (A.overlay B) ∧
      planeNVBConformingFESubmoduleInternal p B≤planeNVBConformingFESubmoduleInternal p (A.overlay B) := by
  have h₁ := A.feSpace_subset_of_history_internal (A.overlay B) p
    (fun z hz => ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl hz))
  have h₂ := B.feSpace_subset_of_history_internal (A.overlay B) p
    (fun z hz => ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr hz))
  rw [← planeNVBConformingFESubmodule_coe_internal,← planeNVBConformingFESubmodule_coe_internal] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem PlaneNVBMeshV2.localEndpointOverlaySpaces_internal
    (L M R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) :
    let U := (L.overlay M).overlay R
    let S := planeNVBConformingFESubmoduleInternal p
    S M≤S (L.overlay M) ∧ S M≤S (M.overlay R) ∧ S (L.overlay M)≤S U ∧ S (M.overlay R)≤S U := by
  intro U S
  refine ⟨(L.localOverlayFESubmodule_internal M p).2,(M.localOverlayFESubmodule_internal R p).1,
    ((L.overlay M).localOverlayFESubmodule_internal R p).1,?_⟩
  have h := (M.overlay R).feSpace_subset_of_history_internal U p (fun z hz => by
    apply ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr
    rcases ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mp hz with hm|hr
    · exact .inl (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr hm))
    · exact .inr hr)
  rw [← planeNVBConformingFESubmodule_coe_internal,← planeNVBConformingFESubmodule_coe_internal] at h
  exact h

/-- The core L² projector as an ambient-valued bounded map. -/
noncomputable def PlaneNVBMeshV2.localAmbientMassProjectorInternal
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) :
    SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω →L[ℝ] SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω :=
  (planeNVBConformingFESubmoduleInternal p M).subtypeL.comp (M.massProjectorInternal p)

end SpaceTimeOptimality.Optimality
