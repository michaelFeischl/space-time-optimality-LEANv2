module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedTimeFELiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialFECellPolynomialLinearInternal

/-! Physical equality of the selected polynomial of a reduced outgoing
trace on its containing cell and its refinement. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace Filter

namespace SpaceTimeOptimality.Optimality

theorem PlaneNVBMeshV2.cellPolynomial_eq_of_nestedCell_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M D : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {q : ℕ // 1≤q})
    (n : Fin M.val.leafNodes.length) (m : Fin D.val.leafNodes.length)
    (h : (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior⊆
      (a.nodeTriangle (D.val.leafNodes.get m)).triangle.closedInterior)
    (u : planeNVBConformingFESubmoduleInternal p M) (v : planeNVBConformingFESubmoduleInternal p D)
    (huv : u.val=v.val) :
    M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u=
      D.cellPolynomialLinear_internal p _ (List.get_mem D.val.leafNodes m) v := by
  apply M.cellPolynomialValueGerm_injective_internal p _ (List.get_mem _ n)
  rw [M.cellPolynomialLinear_germ_internal p _ (List.get_mem _ n) u,huv]
  apply Germ.coe_eq.mpr
  exact ae_mono (Measure.restrict_mono_set _ h)
    (Germ.coe_eq.mp (D.cellPolynomialLinear_germ_internal p _ (List.get_mem _ m) v)).symm

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length)

noncomputable def planeNVBSelectedReducedTraceInternal :
    planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i) :=
  ⟨(PolynomialModule.eval (I.cut i.succ) (planeNVBProjectedTimeFELiftInternal I M j p x hx f i)).val,
    (planeNVBProjectedTimeFELift_spec_internal I M j p x hx f i).2.2⟩

/-- On every physical fine cell the outgoing polynomial is precisely
the one carried by its unique containing reduced triangle. -/
theorem planeNVBSelectedReducedTrace_cellPolynomial_internal :
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    let D := planeNVBReducedSpatialInternal I M i
    let m := planeNVBReducedCellIndexInternal I M i n
    (M i).cellPolynomialLinear_internal p _ (List.get_mem _ n) (PolynomialModule.eval (I.cut i.succ) W)=
      D.cellPolynomialLinear_internal p _ (List.get_mem _ m) (planeNVBSelectedReducedTraceInternal I M j p x hx f i) :=
  (M i).cellPolynomial_eq_of_nestedCell_internal _ p n _ (planeNVBReducedCell_contains_internal I M i n) _ _ rfl

end SpaceTimeOptimality.Optimality
