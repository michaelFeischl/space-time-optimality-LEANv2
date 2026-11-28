module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InnerCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Dual
public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

public section

open MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The actual dual Riesz representative only needs its gradient on the
measurable patch that supports the test gradient. -/
theorem planeNVBLocalDualRiesz_bound_internal
    (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (K : Set NVBPlane) (hK : MeasurableSet K)
    (g : SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (ψ : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) := g
    let R : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
      (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
    let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω R
    let Dψ : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω ψ
    let hF : MemLp (K.indicator (DG : NVBPlane → NVBPlane)) 2
      (volume.restrict (Ω : Set NVBPlane)) :=
      (Lp.memLp DG).indicator hK.nullMeasurableSet
    let F := hF.toLp (K.indicator (DG : NVBPlane → NVBPlane))
    (∀ᵐ x ∂volume.restrict (Ω : Set NVBPlane), x ∉ K → Dψ x = 0) →
      |L ψ| ≤ ‖F‖ * ‖Dψ‖ := by
  intro L R DG Dψ hF F hsupp
  have hR : L ψ = inner ℝ DG Dψ := by
    rw [← InnerProductSpace.toDual_symm_apply]
    rw [SpatialH10.inner_eq_gradientInner]
    rfl
  have hFinner : inner ℝ F Dψ = inner ℝ DG Dψ := by
    change (∫ x, inner ℝ (F x) (Dψ x) ∂volume.restrict (Ω : Set NVBPlane)) =
      (∫ x, inner ℝ (DG x) (Dψ x) ∂volume.restrict (Ω : Set NVBPlane))
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hsupp] with x hx hy
    by_cases hxK : x ∈ K
    · rw [hx, Set.indicator_of_mem hxK]
    · rw [hx, Set.indicator_of_notMem hxK, hy hxK]
      simp
  rw [hR, ← hFinner]
  exact abs_real_inner_le_norm F Dψ

/-- The localized `L²` norm in the preceding bound is exactly the physical
patch integral of the Riesz gradient squared. -/
theorem planeNVBLocalDualRiesz_patchNormSq_internal
    (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (K : Set NVBPlane) (hK : MeasurableSet K)
    (g : SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) :
    let L : StrongDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) := g
    let R : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
      (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm L
    let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω R
    let hF : MemLp (K.indicator (DG : NVBPlane → NVBPlane)) 2
      (volume.restrict (Ω : Set NVBPlane)) :=
      (Lp.memLp DG).indicator hK.nullMeasurableSet
    let F := hF.toLp (K.indicator (DG : NVBPlane → NVBPlane))
    ‖F‖ ^ 2 = ∫ x in K, ‖DG x‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane) := by
  intro L R DG hF F
  rw [← real_inner_self_eq_norm_sq F]
  change (∫ x, inner ℝ (F x) (F x) ∂volume.restrict (Ω : Set NVBPlane)) = _
  simp_rw [real_inner_self_eq_norm_sq]
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  change F x = K.indicator (DG : NVBPlane → NVBPlane) x at hx
  rw [hx]
  by_cases hxK : x ∈ K
  · simp [hxK]
  · simp [hxK]

end SpaceTimeOptimality.Optimality

