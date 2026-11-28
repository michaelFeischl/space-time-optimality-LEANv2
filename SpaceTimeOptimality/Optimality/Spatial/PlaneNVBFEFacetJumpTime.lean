module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxJump
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBDirectedFacetIndex
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Semantics.TimeSlab

/-! The physical Bochner L² normal-flux jump of an actual planar FE time polynomial. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBFEFacetJumpTimeInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (i : Fin I.slabCount) (e : M.directedFacetIndexInternal) :
    Lp (Lp ℝ 2 ((μH[1]).restrict
      ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior)) 2
      (volume.restrict (I.slab i)) := by
  let J := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let P := PolynomialModule.map ℝ J.toLinearMap B
  change Lp (Lp ℝ 2 ((μH[1]).restrict
      ((a.nodeTriangle (M.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior)) 2
      (volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ)))
  exact heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ) P

end SpaceTimeOptimality.Optimality
