module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineGradientCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.SimplicialProjectedTimeSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalEstimatorInternal

/-! Global L² gradient of the actual selected fine solution. It can be
restricted to search intervals spanning several different fine slabs. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))

theorem planeNVBSearchCellFineGradient_ae_internal (i : Fin I.slabCount) :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    ∀ᵐ t ∂volume.restrict (I.slab i), planeNVBSearchCellFineGradientInternal I M j p x hx f t=
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
  exact ((planeNVBSearchCellFineGradient_eq_iff I M j p x hx f
    (planeNVBSearchCellFineGradientInternal I M j p x hx f)).mp rfl) i

end SpaceTimeOptimality.Optimality
