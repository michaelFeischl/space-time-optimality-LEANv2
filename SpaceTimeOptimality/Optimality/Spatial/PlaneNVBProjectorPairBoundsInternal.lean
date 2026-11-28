module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectorWeightComparisonInternal

/-! The weighted mass and energy projector estimates in terms of the defining L² pairing. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- Whole-carrier formulation of (model:projectors) by the defining L²
pairing. The same constant bounds spatial energy and the area-weighted norm. -/
theorem planeNVB_area_projector_pair_bounds_iff_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (C : {c : ℝ // 0<c}) :
    (∀ (h : SpatialL2 ⟨2,by decide⟩ Ω)
        (w : planeNVBConformingFESubmoduleInternal p M),
      (∀ z : planeNVBConformingFESubmoduleInternal p M,⟪z.val.value.val,w.val.value.val⟫_ℝ=⟪z.val.value.val,h⟫_ℝ) →
      M.fullInvAreaMassNormInternal w.val.value.val≤C.val*M.fullInvAreaMassNormInternal h ∧
        ∀ u : SpatialH10 ⟨2,by decide⟩ Ω,u.value.val=h → ‖w‖≤C.val*‖u‖) ↔
    M.FullMassProjectorAreaStabilityAtInternal p C := by
  constructor
  · intro bounds
    constructor
    · intro h
      exact (bounds h (M.fullMassProjectorInternal p h) (M.fullMassProjector_pair_internal p h)).1
    · intro u
      exact (bounds u.value.val (M.fullMassProjectorInternal p u.value.val)
        (M.fullMassProjector_pair_internal p u.value.val)).2 u rfl
  · intro bounds h w pair
    have eq : w=M.fullMassProjectorInternal p h :=
      (M.fullMassProjector_existsUnique_internal p h).unique pair (M.fullMassProjector_pair_internal p h)
    subst w
    refine ⟨bounds.1 h,?_⟩
    rintro u rfl
    exact bounds.2 u


/-- Whole-carrier formulation of (the companion projector bound) by the defining L²
pairing. The same constant bounds spatial energy and the inverse-diameter-weighted norm. -/
theorem planeNVB_diameter_projector_pair_bounds_iff_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q}) (C : {c : ℝ // 0<c}) :
    (∀ (h : SpatialL2 ⟨2,by decide⟩ Ω)
        (w : planeNVBConformingFESubmoduleInternal p M),
      (∀ z : planeNVBConformingFESubmoduleInternal p M,⟪z.val.value.val,w.val.value.val⟫_ℝ=⟪z.val.value.val,h⟫_ℝ) →
      M.fullInvDiameterMassNormInternal w.val.value.val≤C.val*M.fullInvDiameterMassNormInternal h ∧
        ∀ u : SpatialH10 ⟨2,by decide⟩ Ω,u.value.val=h → ‖w‖≤C.val*‖u‖) ↔
    M.FullMassProjectorStabilityAtInternal p C := by
  constructor
  · intro bounds
    constructor
    · intro h
      exact (bounds h (M.fullMassProjectorInternal p h) (M.fullMassProjector_pair_internal p h)).1
    · intro u
      exact (bounds u.value.val (M.fullMassProjectorInternal p u.value.val)
        (M.fullMassProjector_pair_internal p u.value.val)).2 u rfl
  · intro bounds h w pair
    have eq : w=M.fullMassProjectorInternal p h :=
      (M.fullMassProjector_existsUnique_internal p h).unique pair (M.fullMassProjector_pair_internal p h)
    subst w
    refine ⟨bounds.1 h,?_⟩
    rintro u rfl
    exact bounds.2 u

end SpaceTimeOptimality.Optimality
