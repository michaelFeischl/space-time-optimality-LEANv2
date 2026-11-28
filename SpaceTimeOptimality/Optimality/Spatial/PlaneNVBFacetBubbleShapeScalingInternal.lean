module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTriangleShapeEstimates

/-! Uniform physical edge-length comparison and the polynomial inverse
inequality on descendant triangles of one fixed tagged initial family. -/

public section

open Set Metric MeasureTheory EuclideanGeometry

namespace SpaceTimeOptimality.Optimality

/-- For any two distinct vertices of a descendant triangle, both edge
length and the square root of physical Lebesgue area determine each other
with one initial-mesh constant. -/
theorem PlaneNVBInitialV2.facetBubble_edgeArea_internal {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) :
    ∃ D : ℝ,1≤D ∧ ∀ (z : PlaneNVBNode r) (A B : NVBPlane),
      let t := a.nodeTriangle z
      let h := Real.sqrt (volume.real t.triangle.closedInterior)
      A∈range t.triangle.points → B∈range t.triangle.points → A≠B → h≤D*dist A B ∧ dist A B≤D*h := by
  obtain ⟨σ,hσ,hshape⟩ := a.exists_uniform_diam_area_internal
  refine ⟨Real.sqrt σ, by simpa using Real.sqrt_le_sqrt hσ, ?_⟩
  intro z A B t h hA hB hAB
  exact t.edge_area_comparison (zero_lt_one.trans_le hσ) (hshape z).2 A B hA hB hAB

/-- A degree-only radial sampling estimate and the initial-family shape
bound give a scaled inverse inequality for any physical triangle
polynomial, including the weighted degree-(p+1) facet extension. -/
theorem PlaneNVBInitialV2.facetBubble_polynomialInverse_internal {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (p : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (z : PlaneNVBNode r) (q : MvPolynomial (Fin 2) ℝ),q.totalDegree≤p →
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      let g := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
      volume.real K * (∫ x in K,‖gradient g x‖^2) ≤ C*(∫ x in K,(g x)^2) := by
  obtain ⟨σ,hσ,hshape⟩ := a.exists_uniform_diam_area_internal
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_polynomial_inverse p σ (zero_lt_one.trans_le hσ)
  exact ⟨C,hC,fun z => h (a.nodeTriangle z) (hshape z).2⟩

end SpaceTimeOptimality.Optimality
