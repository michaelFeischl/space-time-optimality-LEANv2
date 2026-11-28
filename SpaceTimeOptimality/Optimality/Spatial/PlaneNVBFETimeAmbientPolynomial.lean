module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrial

/-! The coefficientwise inclusion of the actual slab FE polynomial into the
physical ambient Sobolev space. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T) (j : ℕ)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p ⟨j+2,Nat.le_add_left 2 j⟩ i)

/-- Embed the true FE coefficients as fields in the ambient energy space. -/
noncomputable def planeNVBFETimeAmbientPolynomialInternal :
    PolynomialModule ℝ (SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :=
  PolynomialModule.map ℝ (planeNVBConformingFESubmoduleInternal p (M i)).subtype B.val

end SpaceTimeOptimality.Optimality
