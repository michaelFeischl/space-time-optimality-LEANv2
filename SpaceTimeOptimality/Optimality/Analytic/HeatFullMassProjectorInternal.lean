module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEnergyLiftMassProjectorInternal

/-! The genuine full-H mass orthogonal projector lifted into a finite
energy-space submodule through an injective V-to-H map. -/

@[expose] public section

open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : V →L[ℝ] H) (hk : Function.Injective K)
    (W : Submodule ℝ V) [FiniteDimensional ℝ W]

/-- Orthogonal projection of every H datum onto the actual finite H image,
with its unique representative in W. -/
noncomputable def heatFullMassProjectorInternal : H →L[ℝ] W := by
  let J := K.comp W.subtypeL
  let S := LinearMap.range J.toLinearMap
  let e : W ≃ₗ[ℝ] S := LinearEquiv.ofInjective J.toLinearMap
    (hk.comp Subtype.val_injective)
  letI : FiniteDimensional ℝ S := e.finiteDimensional
  exact e.symm.toLinearMap.toContinuousLinearMap.comp S.orthogonalProjectionOnto

/-- Every mass pairing with an actual finite-element test is preserved. -/
theorem heatFullMassProjector_pair_internal (h : H) (z : W) :
    ⟪K z.val,K (heatFullMassProjectorInternal K hk W h).val⟫_ℝ=
      ⟪K z.val,h⟫_ℝ := by
  let J := K.comp W.subtypeL
  let S := LinearMap.range J.toLinearMap
  let e : W ≃ₗ[ℝ] S := LinearEquiv.ofInjective J.toLinearMap
    (hk.comp Subtype.val_injective)
  letI : FiniteDimensional ℝ S := e.finiteDimensional
  have he := congrArg Subtype.val (e.apply_symm_apply (S.orthogonalProjectionOnto h))
  change J (heatFullMassProjectorInternal K hk W h)=S.starProjection h at he
  change ⟪J z,J (heatFullMassProjectorInternal K hk W h)⟫_ℝ=_
  have mem : J z∈S := ⟨z,rfl⟩
  rw [he,← Submodule.inner_starProjection_left_eq_right,S.starProjection_eq_self_iff.mpr mem]
  rfl

include hk

/-- The source mass equation uniquely characterizes the lifted projection
for every H datum, including data outside the energy space. -/
theorem heatFullMassProjector_existsUnique_internal (h : H) :
    ∃! w : W, ∀ z : W, ⟪K z.val,K w.val⟫_ℝ=⟪K z.val,h⟫_ℝ := by
  let F := heatFullMassProjectorInternal K hk W
  refine ⟨F h,heatFullMassProjector_pair_internal K hk W h,?_⟩
  intro w hw
  let d := w-F h
  have hself : ⟪K d.val,K d.val⟫_ℝ=0 := by
    have hK : K d.val=K w.val-K (F h).val := map_sub K _ _
    conv_lhs => rhs; rw [hK]
    rw [inner_sub_right]
    exact sub_eq_zero.mpr ((hw d).trans (heatFullMassProjector_pair_internal K hk W h d).symm)
  have hz : d=0 := Subtype.ext (hk ((inner_self_eq_zero.mp hself).trans (map_zero K).symm))
  exact sub_eq_zero.mp hz

/-- The full-H and energy-input mass projectors are literally the same
unique mass representative when the H datum comes from V. -/
theorem heatFullMassProjector_energy_agree_internal (u : V) :
    heatFullMassProjectorInternal K hk W (K u)=
      heatEnergyLiftMassProjectorInternal K hk W u := by
  let H := heatFullMassProjector_existsUnique_internal K hk W (K u)
  have hF := H.choose_spec.2 (heatFullMassProjectorInternal K hk W (K u))
    (heatFullMassProjector_pair_internal K hk W (K u))
  have hE := H.choose_spec.2 (heatEnergyLiftMassProjectorInternal K hk W u)
    (heatEnergyLiftMassProjector_pair_internal K hk W u)
  exact hF.trans hE.symm

end SpaceTimeOptimality.Optimality
