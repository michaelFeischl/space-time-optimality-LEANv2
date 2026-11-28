module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphBilinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectionContinuousLinearMapInternal

/-! The discrete elliptic inverse of a restricted dual load in the auxiliary
spatial energy space. Its L² lift preserves all tests in that space and
commutes with the actual temporal data projection. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (S : Submodule ℝ V) [CompleteSpace S]

/-- The Riesz representative in the spatial subspace S, embedded in V.
This is the discrete elliptic inverse in spatial energy coordinates. -/
noncomputable def heatOverlayLoadRieszInternal : StrongDual ℝ V →L[ℝ] V :=
  let R : StrongDual ℝ V →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  S.starProjection.comp R

theorem heatOverlayLoadRiesz_mem_internal (d : StrongDual ℝ V) :
    heatOverlayLoadRieszInternal S d ∈ S := S.starProjection_apply_mem _

/-- Its exact elliptic equation on every test in S. -/
theorem heatOverlayLoadRiesz_pair_internal (d : StrongDual ℝ V) (v : V) (hv : v∈S) :
    inner ℝ (heatOverlayLoadRieszInternal S d) v = d v := by
  let u := (InnerProductSpace.toDual ℝ V).symm d
  change inner ℝ (S.starProjection u) v = _
  rw [Submodule.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hv]
  exact InnerProductSpace.toDual_symm_apply

/-- Its norm is precisely the dual norm restricted to S, even when S is
zero dimensional. -/
theorem heatOverlayLoadRiesz_norm_eq_restriction_internal (d : StrongDual ℝ V) :
    ‖heatOverlayLoadRieszInternal S d‖ = ‖d.comp S.subtypeL‖ := by
  let v : S := ⟨_,heatOverlayLoadRiesz_mem_internal S d⟩
  have he : (InnerProductSpace.toDual ℝ S) v = d.comp S.subtypeL :=
    ContinuousLinearMap.ext (fun y => heatOverlayLoadRiesz_pair_internal S d y.val y.property)
  calc
    _ = ‖(InnerProductSpace.toDual ℝ S) v‖ := ((InnerProductSpace.toDual ℝ S).norm_map v).symm
    _ = _ := congrArg norm he

theorem heatOverlayLoadRiesz_contractive_internal :
    ‖heatOverlayLoadRieszInternal S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro d
  rw [one_mul,heatOverlayLoadRiesz_norm_eq_restriction_internal]
  exact (d.comp S.subtypeL).opNorm_le_bound (norm_nonneg d) (fun v => d.le_opNorm v.val)

/-- Restricting the actual degree-k projected dual data to the common
spatial space agrees with first restricting and then time-projecting. -/
theorem heatOverlayLoadRiesz_timeProjection_internal (k : ℕ) (a b : ℝ) (hab : a<b) :
    letI : InnerProductSpace ℝ (StrongDual ℝ V) := heatDualRieszInnerInternal V
    ∀ d : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo a b)),
      heatHilbertSlabPolynomialProjection_internal k a b hab ((heatOverlayLoadRieszInternal S).compLp d) =
        (heatOverlayLoadRieszInternal S).compLp (heatHilbertSlabPolynomialProjection_internal k a b hab d) := by
  letI : InnerProductSpace ℝ (StrongDual ℝ V) := heatDualRieszInnerInternal V
  exact heatHilbertSlabPolynomialProjection_compLp_internal (heatOverlayLoadRieszInternal S) k a b hab

/-- The L² norm of an increment in restricted data is bounded by its original
dual norm on the full domain. -/
theorem heatOverlayLoadRiesz_time_norm_le_internal {μ : Measure ℝ}
    (d : Lp (StrongDual ℝ V) 2 μ) : ‖(heatOverlayLoadRieszInternal S).compLp d‖ ≤ ‖d‖ :=
  ((heatOverlayLoadRieszInternal S).norm_compLp_le d).trans
    ((mul_le_mul_of_nonneg_right (heatOverlayLoadRiesz_contractive_internal S) (norm_nonneg d)).trans_eq (one_mul _))

end SpaceTimeOptimality.Optimality
