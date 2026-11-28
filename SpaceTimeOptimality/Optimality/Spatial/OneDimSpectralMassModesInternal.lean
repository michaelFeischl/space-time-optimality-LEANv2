module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralStiffnessMassModesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEStageDimensionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationProjectorInternal

/-! Physical mass and stiffness modes and restricted pivot dual norm
on the actual conforming interval finite element space. -/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}}
  [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})

theorem OneDimForestMesh.spectralMassModes_internal (M : OneDimForestMesh D roots) (p : {q : ℕ // 1≤q}) :
    let W := oneDimConformingFESpaceSubmodule D roots p M
    let J := (spatialH10ValueContinuousInternal n₁ D.openDomain).comp W.subtypeL
    ∃ (eig : Fin (Module.finrank ℝ W) → ℝ) (φ : Fin (Module.finrank ℝ W) → W),
      (∀ i,0<eig i) ∧ (∀ i j,⟪J (φ i),J (φ j)⟫_ℝ=if i=j then 1 else 0) ∧
      (∀ i j,⟪φ i,φ j⟫_ℝ=if i=j then eig i else 0) ∧
      (∀ x : W,(∑ i,⟪J (φ i),J x⟫_ℝ • φ i)=x) := by
  intro W J
  letI : FiniteDimensional ℝ W := oneDimConformingFESpaceSubmodule_finiteDimensional D roots p M
  obtain ⟨eigs,φ,hpos,hm,hs,hspan,_⟩ := heatSpectral_stiffnessMassModes_internal J
    ((spatialH10ValueContinuousInternal_injective n₁ D.openDomain).comp Subtype.val_injective)
  exact ⟨eigs,φ,hpos,hm,hs,hspan⟩

/-- The L² pivot on W tested on arbitrary energy functions is at most
the projector stability constant times its restriction to W. The latter
is at most the full pivot norm by the isometric energy-space inclusion. -/
theorem OneDimForestMesh.spectralPivot_norm_comparison_internal (M : OneDimForestMesh D roots)
    (p : {q : ℕ // 1≤q}) (C : ℝ) (hC : 0≤C)
    (hstab : ∀ u : SpatialH10 n₁ D.openDomain,‖oneDimSpatialH10Projection D roots p M u‖≤C*‖u‖) :
    let W := oneDimConformingFESpaceSubmodule D roots p M
    ∀ z : W,let d : SpatialH10 n₁ D.openDomain →L[ℝ] ℝ := spatialGelfandPivotCLMInternal n₁ D.openDomain z.val.value.val
      ‖d.comp W.subtypeL‖≤‖d‖ ∧ ‖d‖≤C*‖d.comp W.subtypeL‖ := by
  intro W z d
  let K := spatialH10ValueContinuousInternal n₁ D.openDomain
  let S := oneDimConformingFESpaceL2Submodule D roots p M
  have member : K z.val∈S := by
    change K z.val∈(S:Set (SpatialL2 n₁ D.openDomain))
    rw [oneDimConformingFESpaceL2Submodule_coe]
    exact ⟨z.val,oneDimConformingFESpaceSubmodule_coe D roots p M ▸ z.property,rfl⟩
  constructor
  · exact (d.comp W.subtypeL).opNorm_le_bound (norm_nonneg _) fun x => d.le_opNorm x.val
  · apply d.opNorm_le_bound (mul_nonneg hC (norm_nonneg (d.comp W.subtypeL)))
    intro u
    let v := oneDimSpatialH10Projection D roots p M u
    have hp := ((oneDimSpatialH10Projection_iff D roots p M u v).mpr rfl)
    let vW : W := ⟨v,by
      change v∈(oneDimConformingFESpaceSubmodule D roots p M : Set (SpatialH10 n₁ D.openDomain))
      rw [oneDimConformingFESpaceSubmodule_coe]
      exact hp.1⟩
    have hvalue : K v=S.starProjection (K u) := hp.2.trans (oneDimSpatialL2Projection_eq_starProjection D roots p M _)
    have horth := (S.mem_orthogonal (K u-S.starProjection (K u))).mp (S.sub_starProjection_mem_orthogonal _) (K z.val) member
    have hdu : d u=d v := by
      rw [← hvalue,inner_sub_right] at horth
      exact (spatialGelfandPivotCLMInternal_apply_apply n₁ D.openDomain z.val.value.val u).trans
        ((sub_eq_zero.mp horth).trans (spatialGelfandPivotCLMInternal_apply_apply n₁ D.openDomain z.val.value.val v).symm)
    rw [hdu]
    calc
      _ ≤ ‖d.comp W.subtypeL‖*‖vW‖ := (d.comp W.subtypeL).le_opNorm vW
      _ ≤ ‖d.comp W.subtypeL‖*(C*‖u‖) := mul_le_mul_of_nonneg_left (hstab u) (norm_nonneg (d.comp W.subtypeL))
      _ = _ := by ring

end SpaceTimeOptimality.Optimality
