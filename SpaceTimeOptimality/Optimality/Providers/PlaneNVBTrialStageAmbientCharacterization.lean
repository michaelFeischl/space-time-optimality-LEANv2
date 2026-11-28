module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbient

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- Provider for the complete source characterization of the full-trial ambient field:
every candidate has exactly the physical polynomial value and derivative
if and only if it is the chosen pair. No initial value is prescribed. -/
theorem Provider.planeNVBTrialStageAmbientCharacterization
    {Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T}
    {p : {q : ℕ // 1 ≤ q}} {k : {q : ℕ // 2 ≤ q}}
    {P : Q.trialStageInternal p k}
    {z : C(Icc (0 : ℝ) T.val, V₂) × HeatAmbientXFTCIntersection n₂ Ω T} :
    let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp
      (spatialH10ValueContinuousInternal n₂ Ω)
    ((∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
        ∀ ht : t ∈ Icc 0 T.val, z.1 ⟨t, ht⟩ = PolynomialModule.eval t (P.val i)) ∧
      ((show Lp V₂ 2 μT from z.2.val.1) =ᵐ[μT]
        fun t => z.1 (projIcc 0 T.val T.property.le t)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Q.time.slab i),
        (show Lp (SpatialH10Dual n₂ Ω) 2 μT from z.2.val.2.val.2) t =
          J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))))) ↔ z = Q.trialStageAmbientInternal p k P := by
  intro J
  constructor
  · exact (Q.trialStage_ambient_existsUnique p k P).choose_spec.2 z
  · rintro rfl
    exact (Q.trialStage_ambient_existsUnique p k P).choose_spec.1

end SpaceTimeOptimality.Optimality
