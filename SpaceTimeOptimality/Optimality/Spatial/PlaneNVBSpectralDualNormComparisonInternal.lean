module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFullMassProjectorInternal
public import Mathlib.MeasureTheory.Function.L2Space

/-! Full physical and restricted pivot-dual energies on an actual planar FE space. -/
public section
open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

private theorem integral_norm_comparison
    {E A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : E →L[ℝ] A) (N : E →L[ℝ] B) (C : ℝ)
    (hp : ∀ z, ‖L z‖ ≤ ‖N z‖ ∧ ‖N z‖ ≤ C*‖L z‖)
    (a b : ℝ) (u : Lp E 2 (volume.restrict (Ioo a b))) :
    (∫ t in Ioo a b, ‖L (u t)‖^2) ≤ (∫ t in Ioo a b, ‖N (u t)‖^2) ∧
    (∫ t in Ioo a b, ‖N (u t)‖^2) ≤ C^2*(∫ t in Ioo a b, ‖L (u t)‖^2) := by
  have hiN : Integrable (fun t => ‖N (u t)‖^2) (volume.restrict (Ioo a b)) :=
    (N.comp_memLp u).norm.integrable_sq
  have hiL : Integrable (fun t => ‖L (u t)‖^2) (volume.restrict (Ioo a b)) :=
    (L.comp_memLp u).norm.integrable_sq
  refine ⟨integral_mono hiL hiN (fun t =>
    pow_le_pow_left₀ (norm_nonneg _) (hp (u t)).1 2), ?_⟩
  rw [← integral_const_mul]
  apply integral_mono hiN (hiL.const_mul _)
  intro t
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hp (u t)).2 2

private theorem integral_pivot_comparison
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : V →L[ℝ] H) (hK : Function.Injective K) (S : Submodule ℝ V)
    [FiniteDimensional ℝ S] (C : ℝ) (hC : 0 ≤ C)
    (hs : ∀ v, ‖heatEnergyLiftMassProjectorInternal K hK S v‖ ≤ C*‖v‖)
    (a b : ℝ) (u : Lp S 2 (volume.restrict (Ioo a b))) :
    let J := K.comp S.subtypeL
    (∫ t in Ioo a b, ‖(innerSL ℝ (J (u t))).comp J‖^2) ≤
      (∫ t in Ioo a b, ‖(innerSL ℝ (K (u t).val)).comp K‖^2) ∧
    (∫ t in Ioo a b, ‖(innerSL ℝ (K (u t).val)).comp K‖^2) ≤
      C^2*(∫ t in Ioo a b, ‖(innerSL ℝ (J (u t))).comp J‖^2) := by
  intro J
  let full : S →L[ℝ] (V →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ V H ℝ).flip K).comp ((innerSL ℝ).comp J)
  let rest : S →L[ℝ] (S →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ S H ℝ).flip J).comp ((innerSL ℝ).comp J)
  have hp (z : S) : ‖rest z‖ ≤ ‖full z‖ ∧ ‖full z‖ ≤ C*‖rest z‖ :=
    heatEnergyLiftMassProjector_pivot_norm_internal K hK S C hC hs z
  have hfull (z : S) : full z = (innerSL ℝ (K z.val)).comp K := rfl
  have hrest (z : S) : rest z = (innerSL ℝ (J z)).comp J := rfl
  have hh := integral_norm_comparison (E := S) (A := S →L[ℝ] ℝ) (B := V →L[ℝ] ℝ)
    rest full C hp a b u
  simpa only [hrest, hfull] using hh

theorem PlaneNVBMeshV2.pivotIntegral_comparison_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1 ≤ q})
    (Cstb : {c : ℝ // 0 < c}) (hs : M.FullMassProjectorStabilityAtInternal p Cstb) :
    let S := planeNVBConformingFESubmoduleInternal p M
    let J := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp S.subtypeL
    ∀ (a b : ℝ) (u : Lp S 2 (volume.restrict (Ioo a b))),
      (∫ t in Ioo a b, ‖(innerSL ℝ (J (u t))).comp J‖^2) ≤
        (∫ t in Ioo a b,
          ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω (u t).val.value.val‖^2) ∧
      (∫ t in Ioo a b,
          ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω (u t).val.value.val‖^2) ≤
        Cstb.val^2 * (∫ t in Ioo a b, ‖(innerSL ℝ (J (u t))).comp J‖^2) := by
  intro S J a₀ b u
  let K := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  letI : FiniteDimensional ℝ S := planeNVBConformingFESubmodule_finiteDimensional_internal p M
  have hstable (v : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :
      ‖heatEnergyLiftMassProjectorInternal K
        (spatialH10ValueContinuousInternal_injective _ _) S v‖ ≤ Cstb.val*‖v‖ := by
    change ‖M.massProjectorInternal p v‖ ≤ Cstb.val*‖v‖
    rw [← M.fullMassProjector_energy_agree_internal p v]
    exact hs.2 v
  have hp := integral_pivot_comparison K
    (spatialH10ValueContinuousInternal_injective _ _) S Cstb.val Cstb.property.le hstable a₀ b u
  have he (z : S) : ‖spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω z.val.value.val‖ =
      ‖(innerSL ℝ (K z.val)).comp K‖ := by
    change ‖(show SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω →L[ℝ] ℝ from
      spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω z.val.value.val)‖ = _
    apply congrArg norm
    apply ContinuousLinearMap.ext
    intro v
    exact spatialGelfandPivotCLMInternal_apply_apply _ _ _ _
  change (∫ t in Ioo a₀ b, ‖(innerSL ℝ (J (u t))).comp J‖^2) ≤
      (∫ t in Ioo a₀ b, ‖(innerSL ℝ (K (u t).val)).comp K‖^2) ∧
    (∫ t in Ioo a₀ b, ‖(innerSL ℝ (K (u t).val)).comp K‖^2) ≤
      Cstb.val^2*(∫ t in Ioo a₀ b, ‖(innerSL ℝ (J (u t))).comp J‖^2) at hp
  simpa only [he] using hp

end SpaceTimeOptimality.Optimality
