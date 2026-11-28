module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineSlabGradient

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Providers

theorem planeNVBSearchCellFineSlabGradient_eq_iff
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    {I : TimePartition T} {M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a}
    {j : ℕ} {p : {q : ℕ // 1≤q}} {x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω}
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩) := by assumption)
    {f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))}
    {i : Fin I.slabCount}
    {g : Lp (SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (I.slab i))} :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    g = planeNVBSearchCellFineSlabGradientInternal I M j p x hx f i ↔
      ∀ᵐ t ∂volume.restrict (I.slab i), g t =
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
  intro P
  have hg : ∀ᵐ t ∂volume.restrict (I.slab i),
      planeNVBSearchCellFineSlabGradientInternal I M j p x hx f i t =
        SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
    let G := PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (P i)
    apply (heatPolynomialModule_eval_memLp_Ioc_internal G _ _ (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp.trans
    exact Filter.Eventually.of_forall fun t =>
      (PolynomialModule.eval_map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (P i) t).trans
        (spatialH10GradientLinear_apply ⟨2,Nat.zero_lt_succ 1⟩ Ω _)
  constructor
  · rintro rfl
    exact hg
  · intro hv
    exact (existsUnique_planeNVBSearchCellFineSlabGradient I M j p x hx f i).unique hv hg

end SpaceTimeOptimality.Optimality.Providers
