module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalGraphIncrementInternal

/-! Conversion of a nested block's physical solution endpoint difference to
the starting estimator using the independently stated reliability and
quasi-best bounds of the cited Radau paper. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

variable (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hP : P.IsAdmissible Cg Cr)
local notation "Mesh" => OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P

/-- A coarse conforming trial and its refinement have the same entire graph
coordinates. They share their continuous initial trace as well. -/
theorem oneDimTrial_same_graphPoint_of_global_value_internal
    (Q U : OneDimSpaceTimeMesh domain roots T)
    (a : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)
    (b : OneDimRadauTrialGlobalLpIntersection domain roots T U p k) (hab : a.val.val=b.val.val) :
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k a
    let y := oneDimRadauTrialAmbientX_internal domain roots T U p k b
    heatAmbientGraphPointInternal n₁ Ω T x=heatAmbientGraphPointInternal n₁ Ω T y ∧
      oneDimRadauTrialInitialHTrace domain roots T Q p k a=oneDimRadauTrialInitialHTrace domain roots T U p k b := by
  intro x y
  have heq : heatAmbientAsWeakGraphInternal n₁ Ω T x = heatAmbientAsWeakGraphInternal n₁ Ω T y := Subtype.ext
    ((oneDimRadauTrialAmbientX_value_internal domain roots T Q p k a).trans (hab.trans (oneDimRadauTrialAmbientX_value_internal domain roots T U p k b).symm))
  refine ⟨(heatWeakGraphCoordinateLinear_asWeak_internal n₁ Ω T x).symm.trans ((congrArg (heatWeakGraphCoordinateLinearInternal n₁ Ω T) heq).trans (heatWeakGraphCoordinateLinear_asWeak_internal n₁ Ω T y)),?_⟩
  exact (oneDimRadauTrial_graphTrace_eq_initial_internal Q p k a).symm.trans
    ((congrArg (heatWeakTimeGraphTraceZeroLinearInternal n₁ Ω T) heq).trans (oneDimRadauTrial_graphTrace_eq_initial_internal U p k b))

/-- The coarse selected solution is an admissible same-trace competitor on
the fine mesh. Its actual endpoint graph error is therefore controlled by
the initial collective estimator, with all constants explicit. -/
theorem oneDimNestedGraphEndpoint_le_estimator_internal (M N : Mesh) (href : M.val.Reachable k N.val)
    (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f)
    (u : HeatAmbientXFTCIntersection n₁ Ω T) (hu : OneDimExactWeakHeatSolutionInternal f u₀.value.val u)
    (R K : ℝ) (hR : 0≤R) (hK : 0≤K)
    (hrel : OneDimCitedReliabilityAtInternal P p k Cg Cr hP R M u₀ f hf)
    (hbest : OneDimCitedQuasiBestAtInternal P p k Cg Cr hP K N u₀ f) :
    let x (A : Mesh) := oneDimSelectedShiftedGraphPointInternal P p k Cg Cr hP A u₀ h₀ f
    let η := oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
    ‖x N-x M‖^2 ≤ 2*R^2*(1+K)^2*η^2 := by
  intro x η
  let z := heatAmbientGraphPointInternal n₁ Ω T u
  let orig := fun A => oneDimOriginalSolutionGraphPointInternal P p k Cg Cr hP A f u₀.value.val
  let a := oneDimRadauSolution domain roots T p k Cg Cr P hP M f u₀.value.val
  obtain ⟨b,hb,_⟩ := oneDimRadauTrial_existsUnique_on_refinement_internal p k href a
  have hs := oneDimTrial_same_graphPoint_of_global_value_internal p k M.val N.val a b hb.symm
  have htrace := oneDimRadauCollocationEquation_initialTrace_of_reachable domain roots T P M.val p k f u₀.value.val a M.property.1 ⟨u₀,h₀,rfl⟩
    ((oneDimRadauSolution_iff domain roots T p k Cg Cr P hP M f u₀.value.val a).mpr rfl)
  have h := hbest h₀ u hu b (hs.2.symm.trans htrace)
  have hbest' : ‖z-orig N‖ ≤ K*‖z-orig M‖ := h.trans_eq (congrArg (fun y => K*‖z-y‖) hs.1.symm)
  have hd : ‖orig N-orig M‖ ≤ (1+K)*‖z-orig M‖ := by
    have ht : ‖orig N-orig M‖ ≤ ‖orig N-z‖ + ‖z-orig M‖ := by
      simpa only [dist_eq_norm] using dist_triangle (orig N) z (orig M)
    rw [norm_sub_rev (orig N) z] at ht
    exact ht.trans ((add_le_add hbest' (le_refl _)).trans_eq (by ring))
  have hr := oneDimCitedReliability_pooled_sq_internal P p k Cg Cr hP R hR M u₀ f hf h₀ hrel u hu
  have inc : x N-x M=orig N-orig M := oneDimShiftedGraphPoint_increment_internal P p k Cg Cr hP M N u₀ h₀ f
  rw [inc]
  calc
    _ ≤ ((1+K)*‖z-orig M‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hd _
    _ = (1+K)^2*‖z-orig M‖^2 := mul_pow ..
    _ ≤ (1+K)^2*(2*R^2*η^2) := mul_le_mul_of_nonneg_left hr (sq_nonneg _)
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
