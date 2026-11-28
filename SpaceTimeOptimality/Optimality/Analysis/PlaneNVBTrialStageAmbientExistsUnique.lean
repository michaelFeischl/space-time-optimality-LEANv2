module
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStage
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientXFTCIntersection
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleDerivative
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotCLM
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous
import SpaceTimeOptimality.Optimality.Providers.PlaneNVBTrialStageAmbientExistsUnique

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The full actual trial, including every possible initial FE value,
has a uniquely determined continuous representative and genuine FTC field. -/
theorem PlaneNVBSpaceTimeMeshV2.trialStage_ambient_existsUnique
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    ∃! z : C(Icc (0 : ℝ) T.val, V₂) × HeatAmbientXFTCIntersection n₂ Ω T,
      (∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
        ∀ ht : t ∈ Icc 0 T.val, z.1 ⟨t, ht⟩ = PolynomialModule.eval t (P.val i)) ∧
      ((show Lp V₂ 2 μT from z.2.val.1) =ᵐ[μT]
        fun t => z.1 (projIcc 0 T.val T.property.le t)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Q.time.slab i),
        (show Lp (SpatialH10Dual n₂ Ω) 2 μT from z.2.val.2.val.2) t =
          J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i)))) :=

by exact SpaceTimeOptimality.Optimality.Provider.planeNVBTrialStageAmbientExistsUnique

end SpaceTimeOptimality.Optimality

