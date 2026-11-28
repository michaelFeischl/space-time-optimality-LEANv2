module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal

/-! A common diameter-to-area bound for comparing different planar NVB forests. -/

@[expose] public section
open Set Metric MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The squared diameter divided by the area is bounded on every descendant. -/
def PlaneNVBInitialV2.HasShapeBound {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (σ : ℝ) : Prop :=
  ∀ n : PlaneNVBNode r, let K := (a.nodeTriangle n).triangle.closedInterior
    diam K ^ 2 ≤ σ * volume.real K

theorem PlaneNVBInitialV2.exists_shapeBound {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) : ∃ σ : ℝ, 1 ≤ σ ∧ a.HasShapeBound σ := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_uniform_diam_area_internal
  exact ⟨σ,hσ,fun n => (shape n).2⟩

/-- A shape bound on the root triangles gives a common bound on all NVB
descendants, independently of the number of roots and the number of bisections. -/
theorem PlaneNVBInitialV2.shapeBound_of_roots {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (σ : ℝ)
    (shape : ∀ i, let K := (a.val i).triangle.closedInterior
      diam K ^ 2 ≤ σ * volume.real K) : a.HasShapeBound (8 * σ) := by
  intro n
  refine (a.nodeTriangle n).legEnergy_diam_bounds_internal.2.trans ?_
  change 4*((a.val n.root).descendant n.path).legEnergyInternal ≤
    (8*σ)*volume.real ((a.val n.root).descendant n.path).triangle.closedInterior
  rw [TwoDimNVBTriangle.legEnergy_descendant_internal,TwoDimNVBTriangle.area_descendant_internal,
    ← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [(a.val n.root).legEnergy_diam_bounds_internal.1,shape n.root]

end SpaceTimeOptimality.Optimality
