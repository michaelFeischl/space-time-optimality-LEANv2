module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2
public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Topology.Algebra.Order.UpperLower

/-! Literal full planar polynomial trial space, with arbitrary initial value. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- An arbitrary degree-k family on the actual planar time partition, with
physical active FE values, actual reduced outgoing values and matching
adjacent cut traces, with arbitrary initial value. -/
def PlaneNVBSpaceTimeMeshV2.trialStageInternal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) :
    Submodule ℝ (Fin Q.time.slabCount → PolynomialModule ℝ V₂) where
  carrier := {P |
    (∀ i n, k.val < n → (P i).coeff n = 0) ∧
    (∀ i t, t ∈ Icc (Q.time.cut i.castSucc) (Q.time.cut i.succ) →
      PolynomialModule.eval t (P i) ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
    (∀ i, PolynomialModule.eval (Q.time.cut i.succ) (P i) ∈
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ∧
    (∀ i l : Fin Q.time.slabCount, i.succ = l.castSucc →
      PolynomialModule.eval (Q.time.cut i.succ) (P i) =
        PolynomialModule.eval (Q.time.cut l.castSucc) (P l))}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i n _; simp
    · intro i t _; simpa using (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).zero_mem
    · intro i; simpa using (planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)).zero_mem
    · intro i l _; simp
  add_mem' := by
    intro P R hP hR
    rcases hP with ⟨hPd,hPa,hPr,hPm⟩
    rcases hR with ⟨hRd,hRa,hRr,hRm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i n hn
      change (P i).coeff n + (R i).coeff n = 0
      rw [hPd i n hn,hRd i n hn,zero_add]
    · intro i t ht
      change PolynomialModule.eval t (P i + R i) ∈ _
      rw [map_add]
      exact (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).add_mem
        (hPa i t ht) (hRa i t ht)
    · intro i
      change PolynomialModule.eval (Q.time.cut i.succ) (P i + R i) ∈ _
      rw [map_add]
      exact (planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)).add_mem (hPr i) (hRr i)
    · intro i l hil
      change PolynomialModule.eval (Q.time.cut i.succ) (P i + R i) =
        PolynomialModule.eval (Q.time.cut l.castSucc) (P l + R l)
      rw [map_add,map_add,hPm i l hil,hRm i l hil]
  smul_mem' := by
    intro c P hP
    rcases hP with ⟨hPd,hPa,hPr,hPm⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i n hn
      change c • (P i).coeff n = 0
      rw [hPd i n hn,smul_zero]
    · intro i t ht
      change PolynomialModule.eval t (c • P i) ∈ _
      rw [map_smul]
      exact (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).smul_mem c (hPa i t ht)
    · intro i
      change PolynomialModule.eval (Q.time.cut i.succ) (c • P i) ∈ _
      rw [map_smul]
      exact (planeNVBConformingFESubmoduleInternal p
        (planeNVBReducedSpatialInternal Q.time Q.spatial i)).smul_mem c (hPr i)
    · intro i l hil
      change PolynomialModule.eval (Q.time.cut i.succ) (c • P i) =
        PolynomialModule.eval (Q.time.cut l.castSucc) (c • P l)
      rw [map_smul,map_smul,hPm i l hil]

end SpaceTimeOptimality.Optimality
