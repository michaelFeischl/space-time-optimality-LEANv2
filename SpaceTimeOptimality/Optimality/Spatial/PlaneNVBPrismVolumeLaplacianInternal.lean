module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedTimeFELiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianBridgeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap

/-! The selected planar global heat solution has a square-integrable
cellwise classical coordinate Laplacian on each actual time slab. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBProjectedSlabCellLaplacianPolynomialInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, by decide⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (node : PlaneNVBNode r)
    (hnode : node ∈ (M i).val.leafNodes) :
    PolynomialModule ℝ
      (Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior)) :=
  PolynomialModule.map ℝ ((M i).cellCoordinateLaplacianLp_internal p node hnode)
    (planeNVBProjectedTimeFELiftInternal I M j p x hx f i)

noncomputable def planeNVBProjectedSlabCellLaplacianLpInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, by decide⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (node : PlaneNVBNode r)
    (hnode : node ∈ (M i).val.leafNodes) :
    Lp (Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior)) 2
      (volume.restrict (I.slab i)) :=
  heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ)
    (I.cut_strictMono i.castSucc_lt_succ)
    (planeNVBProjectedSlabCellLaplacianPolynomialInternal I M j p x hx f i node hnode)

theorem planeNVBProjectedSlabCellLaplacianLp_ae_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q}) (x : SpatialH10 ⟨2, by decide⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, by decide⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (node : PlaneNVBNode r)
    (hnode : node ∈ (M i).val.leafNodes) :
    ⇑(planeNVBProjectedSlabCellLaplacianLpInternal I M j p x hx f i node hnode) =ᵐ[
      volume.restrict (I.slab i)]
      fun t => (M i).cellCoordinateLaplacianLp_internal p node hnode
        (PolynomialModule.eval t (planeNVBProjectedTimeFELiftInternal I M j p x hx f i)) := by
  let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
  let Q := planeNVBProjectedSlabCellLaplacianPolynomialInternal I M j p x hx f i node hnode
  have h : ⇑(planeNVBProjectedSlabCellLaplacianLpInternal I M j p x hx f i node hnode)
      =ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t Q :=
    (heatPolynomialModule_eval_memLp_Ioc_internal Q _ _
      (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  exact h.trans (Filter.Eventually.of_forall fun t =>
    PolynomialModule.eval_map ℝ ((M i).cellCoordinateLaplacianLp_internal p node hnode) W t)

end SpaceTimeOptimality.Optimality
