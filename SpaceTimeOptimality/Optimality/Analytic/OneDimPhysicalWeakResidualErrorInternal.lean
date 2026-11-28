module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphResidualBoundInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal

/-! The source error bounded by the full physical residual of the actual
selected Radau trial and the original forcing. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- The original unprojected load minus the derivative and elliptic action
of the selected discrete solution, as a functional on all physical tests. -/
noncomputable def oneDimPhysicalWeakResidualInternal (M : Mesh) (u₀ : SpatialL2 n₁ Ω)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) : Lp (SpatialH10 n₁ Ω) 2 μT →L[ℝ] ℝ :=
  innerSL ℝ (heatTimeRieszInverseInternal n₁ Ω T ((spatialGelfandPivotCLMInternal n₁ Ω).compLp f)) -
    heatAmbientGraphBilinearInternal n₁ Ω T (oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀)

theorem oneDimPhysicalWeakResidual_apply_internal (M : Mesh) (u₀ : SpatialL2 n₁ Ω)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (v : Lp (SpatialH10 n₁ Ω) 2 μT) :
    let z := oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀
    oneDimPhysicalWeakResidualInternal P p k Cg Cr hP M u₀ f v =
      heatTimeDualPairingInternal n₁ Ω T ((spatialGelfandPivotCLMInternal n₁ Ω).compLp f) v -
      (heatTimeDualPairingInternal n₁ Ω T z.fst.fst v +
        ∫ t, inner ℝ ((z.fst.snd t).gradient n₁ Ω) ((v t).gradient n₁ Ω) ∂μT) := by
  intro z
  exact congrArg₂ (·-·) (heatTimeRieszInverse_pair_internal n₁ Ω T _ v)
    (heatAmbientGraphBilinear_apply_internal n₁ Ω T z v)

/-- The exact error of the selected solver against any continuous weak
solution is bounded by its full original residual, provided that the
initial datum is represented on the initial FE mesh. -/
theorem oneDimPhysicalWeakResidual_error_internal (M : Mesh) (u₀ : SpatialH10 n₁ Ω)
    (hu₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (u : HeatAmbientXFTCIntersection n₁ Ω T)
    (hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u) :
    ‖heatAmbientGraphPointInternal n₁ Ω T u-oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP M f u₀.value.val‖ ≤
      ‖oneDimPhysicalWeakResidualInternal P p k Cg Cr hP M u₀.value.val f‖ := by
  let s := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
  let y := oneDimRadauTrialAmbientX_internal domain roots T M.val p k s
  let X := heatAmbientGraphPointInternal n₁ Ω T u
  let Y := heatAmbientGraphPointInternal n₁ Ω T y
  let B := heatAmbientGraphBilinearInternal n₁ Ω T
  have hs := (oneDimRadauSolution_iff domain roots T p k Cg Cr P hP M f u₀.value.val s).mpr rfl
  have htr := oneDimRadauCollocationEquation_initialTrace_of_reachable domain roots T P M.val p k f u₀.value.val s M.property.1 ⟨u₀,hu₀,rfl⟩ hs
  have h₀ : X.snd=Y.snd := hu.1.trans (htr.symm.trans (oneDimRadauTrial_graphTrace_eq_initial_internal M.val p k s).symm)
  have hB : B X = innerSL ℝ (heatTimeRieszInverseInternal n₁ Ω T ((spatialGelfandPivotCLMInternal n₁ Ω).compLp f)) := by
    ext v
    exact (hu.2 v).trans (heatTimeRieszInverse_pair_internal n₁ Ω T _ v).symm
  have hr : B (X-Y) = oneDimPhysicalWeakResidualInternal P p k Cg Cr hP M u₀.value.val f := by
    rw [map_sub,hB]
    rfl
  exact (heatAmbientGraph_norm_sub_le_residual_internal n₁ Ω T u y h₀).trans_eq (congrArg norm hr)

end SpaceTimeOptimality.Optimality
