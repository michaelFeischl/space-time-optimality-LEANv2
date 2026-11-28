module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabFELiftInternal

/-! A common coefficient polynomial for the planar volume and facet
operators, taken from the actual selected global physical heat solve. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) (i : Fin I.slabCount)

noncomputable def planeNVBProjectedTimeFELiftInternal :
    PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p (M i)) :=
  heatPhysicalProjectedSlabFELiftInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω I i j
    ((planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose_spec.1.choose_spec.2 i).1

theorem planeNVBProjectedTimeFELift_spec_internal :
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    (∀ m,j+2<m → W.coeff m=0) ∧
    (∀ t : ℝ,(PolynomialModule.eval t W).val=PolynomialModule.eval t (P i)) ∧
    (PolynomialModule.eval (I.cut i.succ) W).val∈planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i) :=
  heatPhysicalProjectedSlabFELift_spec_internal ⟨2,Nat.zero_lt_succ 1⟩ Ω I i j _

end SpaceTimeOptimality.Optimality
