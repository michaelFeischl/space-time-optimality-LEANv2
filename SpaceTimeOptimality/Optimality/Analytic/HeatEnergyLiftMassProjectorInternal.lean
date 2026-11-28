module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralModalEnergyInternal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Lift the ordinary mass-orthogonal projector through the energy-to-mass
embedding. A bound for this explicit projector controls the full pivot norm. -/

@[expose] public section

open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : V →L[ℝ] H) (hk : Function.Injective K) (W : Submodule ℝ V) [FiniteDimensional ℝ W]

/-- The orthogonal projection in H with its output represented in the
finite-dimensional energy subspace W. -/
noncomputable def heatEnergyLiftMassProjectorInternal : V →L[ℝ] W := by
  let J := K.comp W.subtypeL
  let S := LinearMap.range J.toLinearMap
  let e : W ≃ₗ[ℝ] S := LinearEquiv.ofInjective J.toLinearMap (hk.comp Subtype.val_injective)
  letI : FiniteDimensional ℝ S := e.finiteDimensional
  exact e.symm.toLinearMap.toContinuousLinearMap.comp (S.orthogonalProjectionOnto.comp K)

/-- Every mass pairing with a finite-element test is preserved. -/
theorem heatEnergyLiftMassProjector_pair_internal (u : V) (z : W) :
    ⟪K z.val,K (heatEnergyLiftMassProjectorInternal K hk W u).val⟫_ℝ=⟪K z.val,K u⟫_ℝ := by
  let J := K.comp W.subtypeL
  let S := LinearMap.range J.toLinearMap
  let e : W ≃ₗ[ℝ] S := LinearEquiv.ofInjective J.toLinearMap (hk.comp Subtype.val_injective)
  letI : FiniteDimensional ℝ S := e.finiteDimensional
  have he := congrArg Subtype.val (e.apply_symm_apply (S.orthogonalProjectionOnto (K u)))
  change J (heatEnergyLiftMassProjectorInternal K hk W u)=S.starProjection (K u) at he
  change ⟪J z,J (heatEnergyLiftMassProjectorInternal K hk W u)⟫_ℝ=_
  have mem : J z∈S := ⟨z,rfl⟩
  rw [he,← Submodule.inner_starProjection_left_eq_right,S.starProjection_eq_self_iff.mpr mem]
  rfl

theorem heatEnergyLiftMassProjector_fixes_internal (z : W) :
    heatEnergyLiftMassProjectorInternal K hk W z.val=z := by
  let P := heatEnergyLiftMassProjectorInternal K hk W
  let d := P z.val-z
  have h := heatEnergyLiftMassProjector_pair_internal K hk W z.val d
  have he : K d.val=K (P z.val).val-K z.val := map_sub K _ _
  have zero : ⟪K d.val,K d.val⟫_ℝ=0 := by
    conv_lhs => rhs; rw [he]
    rw [inner_sub_right]
    exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp (show d=0 from Subtype.ext (hk ((inner_self_eq_zero.mp zero).trans (map_zero K).symm)))

theorem heatEnergyLiftMassProjector_pivot_norm_internal (C : ℝ) (hC : 0≤C)
    (hstab : ∀ u : V,‖heatEnergyLiftMassProjectorInternal K hk W u‖≤C*‖u‖) (z : W) :
    let d := (innerSL ℝ (K z.val)).comp K
    ‖d.comp W.subtypeL‖≤‖d‖ ∧ ‖d‖≤C*‖d.comp W.subtypeL‖ := by
  intro d
  refine ⟨(d.comp W.subtypeL).opNorm_le_bound (norm_nonneg _) fun x => d.le_opNorm x.val,?_⟩
  apply d.opNorm_le_bound (mul_nonneg hC (norm_nonneg (d.comp W.subtypeL)))
  intro u
  let v := heatEnergyLiftMassProjectorInternal K hk W u
  have h : d u=(d.comp W.subtypeL) v := (heatEnergyLiftMassProjector_pair_internal K hk W u z).symm
  rw [h]
  exact ((d.comp W.subtypeL).le_opNorm v).trans ((mul_le_mul_of_nonneg_left (hstab u) (norm_nonneg _)).trans_eq (by ring))

end SpaceTimeOptimality.Optimality
