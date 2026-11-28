module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStage

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Topology.Algebra.Order.UpperLower

/-! Literal polynomial-stage space for the full planar trial, with arbitrary
initial FE value and all actual continuity and reduced endpoint conditions. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- Complete literal characterization of the planar full trial stage
submodule. No selected solution or ambient-X witness appears in membership. -/
theorem PlaneNVBSpaceTimeMeshV2.mem_trialStageInternal_iff
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (P : Fin Q.time.slabCount → PolynomialModule ℝ V₂) :
    P ∈ Q.trialStageInternal p k ↔
      (∀ i n, k.val < n → (P i).coeff n = 0) ∧
      (∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
        PolynomialModule.eval t (P i) ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
      (∀ i, PolynomialModule.eval (Q.time.cut i.succ) (P i) ∈
        planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ∧
      (∀ i l : Fin Q.time.slabCount, i.succ = l.castSucc →
        PolynomialModule.eval (Q.time.cut i.succ) (P i) =
          PolynomialModule.eval (Q.time.cut l.castSucc) (P l)) := by
  rfl

end SpaceTimeOptimality.Optimality
