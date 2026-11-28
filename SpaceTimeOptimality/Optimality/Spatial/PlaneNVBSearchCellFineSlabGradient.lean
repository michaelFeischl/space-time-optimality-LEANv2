module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineSlabGradientUnique

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))


noncomputable def planeNVBSearchCellFineSlabGradientInternal (i : Fin I.slabCount) :
    Lp (SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (I.slab i)) :=
  let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
  let G := PolynomialModule.map ℝ (spatialH10GradientLinear ⟨2,Nat.zero_lt_succ 1⟩ Ω) (P i)
  heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ) G

end SpaceTimeOptimality.Optimality
