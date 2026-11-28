module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxJumpInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOppositeNormalsInternal

/-! Reversing an interior face's labeling preserves the physical normal
flux jump and its squared edge norm. -/

public section

open MeasureTheory TopologicalSpace Set

namespace SpaceTimeOptimality.Optimality

private theorem polynomial_trace_energy (t : TwoDimNVBTriangle) (i : Fin 3)
    (q : MvPolynomial (Fin 2) ℝ) :
    ‖planeNVBFacetPolynomialTraceInternal t i q‖^2=
      ∫ x,(MvPolynomial.eval (fun j => x j) q)^2 ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planeNVBFacetPolynomialTrace_ae_internal t i q] with x hx
  rw [Real.inner_apply,hx,sq]

namespace PlaneNVBMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

noncomputable def facetReverseNeighborInternal (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) : M.facetNeighborsInternal k.val.1 k.val.2 :=
  ⟨(n,i),(M.facetNeighbors_mem_internal ..).mpr ⟨Ne.symm ((M.facetNeighbors_mem_internal ..).mp k.property).1,
    ((M.facetNeighbors_mem_internal ..).mp k.property).2.symm⟩⟩

/-- Both incidence copies of a physical edge have the same squared norm
for their signed outward-normal jump of an actual FE function. -/
theorem facetFluxJump_normSq_swap_internal (p : {k : ℕ // 1≤k}) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M) :
    ‖M.facetFluxJumpInternal p k.val.1 k.val.2 (M.facetReverseNeighborInternal n i k) u‖^2=
      ‖M.facetFluxJumpInternal p n i k u‖^2 := by
  let t := a.nodeTriangle (M.val.leafNodes.get n)
  let b := a.nodeTriangle (M.val.leafNodes.get k.val.1)
  let q := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u).val
  let v := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) u).val
  change ‖planeNVBFacetPolynomialTraceInternal b k.val.2 (planeNVBNormalPolynomialLinearInternal (b.facetOutwardNormalInternal k.val.2) (v-q))‖^2=
    ‖planeNVBFacetPolynomialTraceInternal t i (planeNVBNormalPolynomialLinearInternal (t.facetOutwardNormalInternal i) (q-v))‖^2
  have hN := M.facetNeighbors_normals_internal n i k
  have hF := (M.facetNeighbors_intersection_internal n i k.val k.property).2
  rw [planeNVBNormalPolynomialLinear_apply_internal,planeNVBNormalPolynomialLinear_apply_internal,
    hN,planeNVBNormalPolynomial_negNormal_internal,planeNVBNormalPolynomial_sub_internal,
    neg_sub,← planeNVBNormalPolynomial_sub_internal,polynomial_trace_energy,polynomial_trace_energy,hF]

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
