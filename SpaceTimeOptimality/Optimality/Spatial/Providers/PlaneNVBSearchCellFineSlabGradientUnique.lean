module

public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientLinearApply

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Providers

theorem existsUnique_planeNVBSearchCellFineSlabGradient
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    {I : TimePartition T} {M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a}
    {j : ℕ} {p : {q : ℕ // 1≤q}} {x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω}
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩) := by assumption)
    {f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))}
    {i : Fin I.slabCount} :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    ∃! g : Lp (SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (I.slab i)),
      ∀ᵐ t ∂volume.restrict (I.slab i), g t =
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
  intro P
  let G := PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (P i)
  let g := heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ) G
  have hg : ∀ᵐ t ∂volume.restrict (I.slab i), g t =
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
    apply (heatPolynomialModule_eval_memLp_Ioc_internal G _ _ (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp.trans
    exact Filter.Eventually.of_forall fun t =>
      (PolynomialModule.eval_map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (P i) t).trans
        (spatialH10GradientLinear_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω _)
  refine ⟨g, hg, ?_⟩
  intro v hv
  exact Lp.ext (Filter.EventuallyEq.trans hv (Filter.EventuallyEq.symm hg))

end SpaceTimeOptimality.Optimality.Providers
