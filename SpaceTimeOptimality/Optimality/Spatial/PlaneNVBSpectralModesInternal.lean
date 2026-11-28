module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpectralForestInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEnergyLiftMassProjectorInternal

/-! Stiffness-weighted coordinates on actual planar finite elements,
including comparison with the physical H⁻¹ pivot on the full energy space. -/

@[expose] public section

open Set TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

noncomputable def PlaneNVBMeshV2.massProjectorInternal (M : Mesh) (p : {d : ℕ // 1≤d}) :
    SpatialH10 n₂ Ω →L[ℝ] (planeNVBConformingFESubmoduleInternal p M) := by
  letI := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  exact heatEnergyLiftMassProjectorInternal (spatialH10ValueContinuousInternal n₂ Ω)
    (spatialH10ValueContinuousInternal_injective n₂ Ω) _

/-- The source's exact spectral coordinates under its energy-space stability
of the physical mass projector on this mesh. The energy and mass formulas are
equalities; the sole stability coefficient is that of the full pivot estimate. -/
theorem PlaneNVBMeshV2.spectralCoordinates_internal (M : Mesh) (p : {d : ℕ // 1≤d}) (C : ℝ) (hC : 0≤C)
    (hstab : ∀ u,‖M.massProjectorInternal p u‖≤C*‖u‖) :
    let W := planeNVBConformingFESubmoduleInternal p M
    let K := spatialH10ValueContinuousInternal n₂ Ω
    let J := K.comp W.subtypeL
    let N := Module.finrank ℝ W
    ∃ (e : Fin N → ℝ) (φ : Fin N → W),
      let c := fun (x : W) (i : Fin N) => ⟪J (φ i),J x⟫_ℝ
      (∀ i,0<e i) ∧ (∀ x : W,(∑ i,c x i • φ i)=x) ∧
      (∀ x : W,‖x‖^2=∑ i,e i*(c x i)^2) ∧
      (∀ x : W,‖J x‖^2=∑ i,(c x i)^2) ∧
      ∀ x : W,
        let d : SpatialH10 n₂ Ω →L[ℝ] ℝ := spatialGelfandPivotCLMInternal n₂ Ω x.val.value.val
        ‖d.comp W.subtypeL‖^2=∑ i,(e i)⁻¹*(c x i)^2 ∧
          ‖d.comp W.subtypeL‖≤‖d‖ ∧ ‖d‖≤C*‖d.comp W.subtypeL‖ := by
  intro W K J N
  letI : FiniteDimensional ℝ W := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  have hinj := spatialH10ValueContinuousInternal_injective n₂ Ω
  obtain ⟨e,φ,hp,expand,energy,mass,dual⟩ := heatSpectral_modalEnergy_internal J (hinj.comp Subtype.val_injective)
  refine ⟨e,φ,hp,expand,energy,mass,?_⟩
  intro x d
  have eq : d=(innerSL ℝ (K x.val)).comp K := by
    ext u
    exact spatialGelfandPivotCLMInternal_apply_apply n₂ Ω x.val.value.val u
  rw [eq]
  exact ⟨dual x,heatEnergyLiftMassProjector_pivot_norm_internal K hinj W C hC hstab x⟩

end SpaceTimeOptimality.Optimality
