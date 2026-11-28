module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectedSlabFacetJumpInternal

/-! An interior facet inside one reduced endpoint element has zero
outgoing normal-derivative jump and zero endpoint-complement energy. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length) (l : Fin 3)
    (s : (M i).facetNeighborsInternal n l)

theorem planeNVBSelectedSlabFacetJump_endpoint_zero_of_sameReduced_internal
    (he : planeNVBReducedCellIndexInternal I M i n=planeNVBReducedCellIndexInternal I M i s.val.1) :
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    (M i).facetFluxJumpInternal p n l s (PolynomialModule.eval (I.cut i.succ) W)=0 := by
  intro W
  let t := a.nodeTriangle ((M i).val.leafNodes.get n)
  let u := PolynomialModule.eval (I.cut i.succ) W
  let q (m : Fin (M i).val.leafNodes.length) :=
    ((M i).cellPolynomialLinear_internal p _ (List.get_mem _ m) u).val
  have hq : q n=q s.val.1 := by
    unfold q
    rw [planeNVBSelectedReducedTrace_cellPolynomial_internal I M j p x hx f i n,
      planeNVBSelectedReducedTrace_cellPolynomial_internal I M j p x hx f i s.val.1,he]
  change planeNVBFacetPolynomialTraceInternal t l
    (planeNVBNormalPolynomialLinearInternal (t.facetOutwardNormalInternal l) (q n-q s.val.1))=0
  rw [hq,sub_self,map_zero,map_zero]

theorem planeNVBSelectedSlabFacetJump_endpointEnergy_zero_of_sameReduced_internal
    (he : planeNVBReducedCellIndexInternal I M i n=planeNVBReducedCellIndexInternal I M i s.val.1) :
    let J := planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s
    ‖I.endpointComplementProjection i (j+2) _ J‖^2=0 := by
  intro J
  rw [planeNVBSelectedSlabFacetJump_endpoint_energy_internal I M j p x hx f i n l s,
    planeNVBSelectedSlabFacetJump_endpoint_zero_of_sameReduced_internal I M j p x hx f i n l s he,
    norm_zero,zero_pow (by decide : 2≠0),mul_zero]

end SpaceTimeOptimality.Optimality
