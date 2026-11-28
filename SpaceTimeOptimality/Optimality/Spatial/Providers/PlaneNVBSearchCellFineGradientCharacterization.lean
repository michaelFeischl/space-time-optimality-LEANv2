module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradient

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Providers

theorem planeNVBSearchCellFineGradient_eq_iff
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    {I : TimePartition T} {M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a}
    {j : ℕ} {p : {q : ℕ // 1≤q}} {x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω}
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩) := by assumption)
    {f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))}
    {g : Lp (SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))} :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    g = planeNVBSearchCellFineGradientInternal I M j p x hx f ↔
      ∀ i : Fin I.slabCount, ∀ᵐ t ∂volume.restrict (I.slab i), g t =
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
  intro P
  constructor
  · rintro rfl
    exact (existsUnique_planeNVBSearchCellFineGradient I M j p x hx f).choose_spec.1
  · intro hg
    exact (existsUnique_planeNVBSearchCellFineGradient I M j p x hx f).choose_spec.2 g hg

end SpaceTimeOptimality.Optimality.Providers
