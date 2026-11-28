module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphPhysicalSolutionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimHeatErrorEstimatesInternal

/-! Existence and uniqueness for the original, unshifted physical load and
the resolved initial datum of the interval instance theorem. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

/-- With the actual resolved datum and original L²(H) load there is
exactly one continuous weak solution in the source ambient FTC space. -/
theorem oneDimResolvedWeakHeatSolution_existsUnique_internal (u₀ : SpatialH10 n₁ Ω)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    ∃! u : HeatAmbientXFTCIntersection n₁ Ω T, OneDimExactWeakHeatSolutionInternal f u₀.value.val u := by
  let k : {q : ℕ // 2≤q} := ⟨2,le_rfl⟩
  let s := (oneDimFirstSlabLifting_existsUnique_internal P p k u₀ h₀).choose
  let w := oneDimRadauTrialAmbientX_internal domain roots T P p k s
  have hrep : oneDimRadauTrialContinuousRepresentative domain roots T P p k s ⟨0,le_rfl,T.property.le⟩=u₀ := by
    simpa only [zero_div,sub_zero,max_eq_left zero_le_one,one_smul] using
      (oneDimFirstSlabLifting_existsUnique_internal P p k u₀ h₀).choose_spec.1 ⟨0,le_rfl,T.property.le⟩
  have hw : (heatAmbientGraphPointInternal n₁ Ω T w).snd=u₀.value.val :=
    (oneDimRadauTrial_graphTrace_eq_initial_internal P p k s).trans (congrArg (fun v : SpatialH10 n₁ Ω => v.value.val) hrep)
  obtain ⟨u,hu,uniq⟩ := heatAmbientGraph_existsUnique_solution_of_lift_internal n₁ Ω T w
    ((spatialGelfandPivotCLMInternal n₁ Ω).compLp f)
  exact ⟨u,⟨hu.1.trans hw,hu.2⟩,fun y h => uniq y ⟨h.1.trans hw.symm,h.2⟩⟩

end SpaceTimeOptimality.Optimality
