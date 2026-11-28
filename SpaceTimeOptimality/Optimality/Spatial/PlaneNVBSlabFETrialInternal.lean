module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedTimeFELiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrial

/-! The literal slab space Y_I: actual degree-k FE polynomials with their
outgoing trace in the actual reduced space, with no left endpoint condition. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)


omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- Complete source membership: the polynomial degree and genuine reduced
outgoing trace, without any condition at the left cut. -/
theorem mem_planeNVBSlabFETrialInternal_iff
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (M i))) :
    B∈planeNVBSlabFETrialInternal I M p k i ↔
      (∀ n, k.val<n → B.coeff n=0) ∧
      (PolynomialModule.eval (I.cut i.succ) B).val∈
        planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i) := by
  rfl

/-- The actual selected Radau FE polynomial belongs to the full source
slab space, including its true reduced outgoing trace. -/
theorem planeNVBProjectedTimeFELift_mem_slabTrial_internal
    (j : ℕ) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    planeNVBProjectedTimeFELiftInternal I M j p x hx f i ∈
      planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i := by
  have h := planeNVBProjectedTimeFELift_spec_internal I M j p x hx f i
  exact ⟨h.1,h.2.2⟩

end SpaceTimeOptimality.Optimality
