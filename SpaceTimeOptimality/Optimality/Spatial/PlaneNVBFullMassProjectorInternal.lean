module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullInvDiameterMassNorm
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullInvAreaMassNorm

public import SpaceTimeOptimality.Optimality.Analytic.HeatFullMassProjectorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralModesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalQuasiInterpolationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal

/-! The full L²(Ω) mass projector on an actual planar NVB finite-element
space and the exact physical-diameter weighted stability use site. -/

@[expose] public section

open Set TopologicalSpace MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "H₂" => SpatialL2 n₂ Ω
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

/-- The actual full-H orthogonal projection onto the H image of the
physical conforming FE space, represented by its unique V-valued FE member. -/
noncomputable def PlaneNVBMeshV2.fullMassProjectorInternal
    (M : Mesh) (p : {q : ℕ // 1≤q}) : H₂ →L[ℝ]
      planeNVBConformingFESubmoduleInternal p M := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatFullMassProjectorInternal (spatialH10ValueContinuousInternal n₂ Ω)
    (spatialH10ValueContinuousInternal_injective n₂ Ω) _

/-- The exact source L² mass pairing with every physical FE test. -/
theorem PlaneNVBMeshV2.fullMassProjector_pair_internal
    (M : Mesh) (p : {q : ℕ // 1≤q}) (h : H₂)
    (z : planeNVBConformingFESubmoduleInternal p M) :
    ⟪z.val.value.val,(M.fullMassProjectorInternal p h).val.value.val⟫_ℝ=
      ⟪z.val.value.val,h⟫_ℝ := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatFullMassProjector_pair_internal (spatialH10ValueContinuousInternal n₂ Ω)
    (spatialH10ValueContinuousInternal_injective n₂ Ω) _ h z

/-- The physical mass pairing characterizes one and only one FE field for
every H datum, including H data that have no Sobolev representative. -/
theorem PlaneNVBMeshV2.fullMassProjector_existsUnique_internal
    (M : Mesh) (p : {q : ℕ // 1≤q}) (h : H₂) :
    ∃! w : planeNVBConformingFESubmoduleInternal p M,
      ∀ z : planeNVBConformingFESubmoduleInternal p M,
        ⟪z.val.value.val,w.val.value.val⟫_ℝ=⟪z.val.value.val,h⟫_ℝ := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatFullMassProjector_existsUnique_internal (spatialH10ValueContinuousInternal n₂ Ω)
    (spatialH10ValueContinuousInternal_injective n₂ Ω) _ h

/-- On energy-space inputs this full-H projector agrees with the already
installed V-to-FE mass projector, with no changed FE meaning. -/
theorem PlaneNVBMeshV2.fullMassProjector_energy_agree_internal
    (M : Mesh) (p : {q : ℕ // 1≤q}) (u : V₂) :
    M.fullMassProjectorInternal p u.value.val=M.massProjectorInternal p u := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatFullMassProjector_energy_agree_internal (spatialH10ValueContinuousInternal n₂ Ω)
    (spatialH10ValueContinuousInternal_injective n₂ Ω) _ u

/-- The literal inverse-diameter formula equals the earlier physical
cellwise ratio formula, including the actual L² restriction on each leaf. -/
theorem PlaneNVBMeshV2.fullInvDiameterMassNorm_eq_internal
    (M : Mesh) (h : H₂) :
    M.fullInvDiameterMassNormInternal h=Real.sqrt (M.localInvDiameterMassSqInternal h) := by
  unfold PlaneNVBMeshV2.localInvDiameterMassSqInternal
  unfold PlaneNVBMeshV2.fullInvDiameterMassNormInternal
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  intro l _
  dsimp only
  rw [div_eq_mul_inv,mul_pow]
  ring

/-- Every actual physical leaf has positive metric diameter, so the source
inverse weight is never a default value on a genuine triangle. -/
theorem PlaneNVBMeshV2.cellDiameter_pos_internal
    (M : Mesh) (l : Fin M.val.leafNodes.length) :
    0<Metric.diam (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior := by
  let t := a.nodeTriangle (M.val.leafNodes.get l)
  have h := t.area_le_diam_sq_internal
  have hp := t.area_pos_internal
  have hn : 0≤Metric.diam t.triangle.closedInterior := Metric.diam_nonneg
  change _≤(Metric.diam t.triangle.closedInterior)^2/2 at h
  by_contra! hz
  rw [le_antisymm hz hn] at h
  linarith

/-- The two source projector-site bounds share exactly one coefficient on
this actual mesh. This is an unasserted cited-input proposition. -/
def PlaneNVBMeshV2.FullMassProjectorStabilityAtInternal
    (M : Mesh) (p : {q : ℕ // 1≤q}) (Cstb : {c : ℝ // 0<c}) : Prop :=
  (∀ h : H₂,
    M.fullInvDiameterMassNormInternal
      (M.fullMassProjectorInternal p h).val.value.val ≤
      Cstb.val*M.fullInvDiameterMassNormInternal h) ∧
  (∀ u : V₂, ‖M.fullMassProjectorInternal p u.value.val‖≤Cstb.val*‖u‖)

/-- The model's distinct area-weighted projector-site proposition. Uniform
comparison with the diameter-weighted companion site requires physical
shape bounds; the two definitions are not definitionally identical. -/
def PlaneNVBMeshV2.FullMassProjectorAreaStabilityAtInternal
    (M : Mesh) (p : {q : ℕ // 1≤q}) (Cstb : {c : ℝ // 0<c}) : Prop :=
  (∀ h : H₂,
    M.fullInvAreaMassNormInternal
      (M.fullMassProjectorInternal p h).val.value.val ≤
      Cstb.val*M.fullInvAreaMassNormInternal h) ∧
  (∀ u : V₂, ‖M.fullMassProjectorInternal p u.value.val‖≤Cstb.val*‖u‖)

/-- The same source coefficient is required at every active physical FE
mesh and every outgoing reduced FE mesh of one actual planar space-time mesh. -/
def PlaneNVBSpaceTimeMeshV2.UsesMassProjectorStabilityInternal
    {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (Cstb : {c : ℝ // 0<c}) : Prop :=
  ∀ i : Fin Q.time.slabCount,
    (Q.spatial i).FullMassProjectorStabilityAtInternal p Cstb ∧
    (planeNVBReducedSpatialInternal Q.time Q.spatial i).FullMassProjectorStabilityAtInternal p Cstb

end SpaceTimeOptimality.Optimality
