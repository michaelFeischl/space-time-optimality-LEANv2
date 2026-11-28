module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFETrialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! Physical time-endpoint energy of the actual directed FE jumps on an
arbitrary outgoing-compatible slab polynomial. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem singleTrace
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i) (e : (M i).directedFacetIndexInternal) :
    let N := M i
    let b := I.cut i.castSucc
    let c := I.cut i.succ
    let U := PolynomialModule.eval c B.val
    ‖I.endpointComplementProjection i k.val _ (planeNVBFEFacetJumpTimeInternal I N p B.val i e)‖^2 =
      ((c-b)/((k.val:ℝ)+1)^2)*‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U‖^2 := by
  intro N b c U
  let h := I.cut_strictMono i.castSucc_lt_succ
  let α := (c-b)/((k.val:ℝ)+1)^2
  let J := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let Q := PolynomialModule.map ℝ J.toLinearMap B.val
  have deg (m : ℕ) (hm : k.val<m) : Q.coeff m=0 := by
    change J (B.val.coeff m)=0
    rw [B.property.1 m hm,map_zero]
  have value : PolynomialModule.eval c Q=J U := PolynomialModule.eval_map ℝ J.toLinearMap B.val c
  have endpoint := heatEndpointComplementProjection_polynomial_norm_sq_internal b c h k.val Q deg
  exact endpoint.trans (congrArg (fun q : Lp ℝ 2 ((μH[1]).restrict
    ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior) => α*‖q‖^2) value)

/-- The full reduced length weight at each directed fine facet factors
through the actual endpoint value of the same slab polynomial. -/
theorem planeNVBFEEndpointFacet_weightedTrace_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i) :
    let N := M i
    let D := planeNVBReducedSpatialInternal I M i
    let H (n : Fin N.val.leafNodes.length) := (a.nodeTriangle
      (D.val.leafNodes.get (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
    let b := I.cut i.castSucc
    let c := I.cut i.succ
    let U := PolynomialModule.eval c B.val
    (∑ e : N.directedFacetIndexInternal, H e.1 * ‖I.endpointComplementProjection i k.val _
      (planeNVBFEFacetJumpTimeInternal I N p B.val i e)‖^2) =
      ((c-b)/((k.val:ℝ)+1)^2) * ∑ e : N.directedFacetIndexInternal,
        H e.1 * ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U‖^2 := by
  intro N D H b c U
  let α := (c-b)/((k.val:ℝ)+1)^2
  let w (e : N.directedFacetIndexInternal) := ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U‖^2
  calc
    _ = ∑ e : N.directedFacetIndexInternal,α*(H e.1 * w e) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (congrArg (H e.1*·) (singleTrace I M p k i B e)).trans (mul_left_comm _ _ _)
    _ = _ := (Finset.mul_sum ..).symm

end SpaceTimeOptimality.Optimality
