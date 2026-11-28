module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageAmbientExistsUnique

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

/-- The chosen full-trial field is fixed by the entire actual polynomial
family, not by a solver equation or an arbitrary representation. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.trialStageAmbientInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Q.trialStageInternal p k) :
    C(Icc (0 : ℝ) T.val, V₂) × HeatAmbientXFTCIntersection n₂ Ω T :=
  (Q.trialStage_ambient_existsUnique p k P).choose

end SpaceTimeOptimality.Optimality
