module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBConformingFESubmodule
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedSpatial
public import Mathlib.Algebra.Polynomial.Module.Basic

/-! The literal slab space Y_I: actual degree-k FE polynomials with their
outgoing trace in the actual reduced space, with no left endpoint condition. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)

def planeNVBSlabFETrialInternal :
    Submodule ℝ (PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (M i))) where
  carrier := {B | (∀ n, k.val<n → B.coeff n=0) ∧
    (PolynomialModule.eval (I.cut i.succ) B).val∈
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)}
  zero_mem' := by
    constructor
    · intro n _; simp
    · simpa using (planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)).zero_mem
  add_mem' := by
    intro B D hB hD
    constructor
    · intro n hn
      change B.coeff n+D.coeff n=0
      rw [hB.1 n hn,hD.1 n hn,zero_add]
    · change (PolynomialModule.eval (I.cut i.succ) (B+D)).val∈_
      rw [map_add]
      exact (planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)).add_mem hB.2 hD.2
  smul_mem' := by
    intro c B hB
    constructor
    · intro n hn
      change c • B.coeff n=0
      rw [hB.1 n hn,smul_zero]
    · change (PolynomialModule.eval (I.cut i.succ) (c • B)).val∈_
      rw [map_smul]
      exact (planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)).smul_mem c hB.2

end SpaceTimeOptimality.Optimality
