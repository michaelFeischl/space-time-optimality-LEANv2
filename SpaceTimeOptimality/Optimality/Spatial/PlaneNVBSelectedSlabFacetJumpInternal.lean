module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedTimeFELiftInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxJumpInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! The signed interior facet jump of the actual planar Radau solution
on a physical half-open slab, and its exact endpoint-complement energy. -/

@[expose] public section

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

noncomputable def planeNVBSelectedSlabFacetPolynomialInternal : PolynomialModule ℝ (Lp ℝ 2 ((μH[1]).restrict ((a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.faceOpposite l).closedInterior)) :=
  PolynomialModule.map ℝ ((M i).facetFluxJumpInternal p n l s).toLinearMap
    (planeNVBProjectedTimeFELiftInternal I M j p x hx f i)

theorem planeNVBSelectedSlabFacetPolynomial_spec_internal :
    let Q := planeNVBSelectedSlabFacetPolynomialInternal I M j p x hx f i n l s
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    (∀ m,j+2<m → Q.coeff m=0) ∧
    ∀ t : ℝ, PolynomialModule.eval t Q = (M i).facetFluxJumpInternal p n l s (PolynomialModule.eval t W) := by
  intro Q W
  have hd := (planeNVBProjectedTimeFELift_spec_internal I M j p x hx f i).1
  refine ⟨?_,fun t => PolynomialModule.eval_map ℝ ((M i).facetFluxJumpInternal p n l s).toLinearMap W t⟩
  intro m hm
  change (M i).facetFluxJumpInternal p n l s (W.coeff m)=0
  rw [hd m hm,map_zero]

/-- True Bochner jump field of the selected solution in
L²(time;L²(Hausdorff¹ on the physical edge)). -/
noncomputable def planeNVBSelectedSlabFacetJumpInternal : Lp (Lp ℝ 2 ((μH[1]).restrict ((a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.faceOpposite l).closedInterior)) 2 (volume.restrict (I.slab i)) :=
  heatPolynomialModule_evalLp_Ioc_internal (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    (planeNVBSelectedSlabFacetPolynomialInternal I M j p x hx f i n l s)

theorem planeNVBSelectedSlabFacetJump_ae_internal :
    let J := planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    ⇑J=ᵐ[volume.restrict (I.slab i)] fun t => (M i).facetFluxJumpInternal p n l s (PolynomialModule.eval t W) := by
  intro J W
  let Q := planeNVBSelectedSlabFacetPolynomialInternal I M j p x hx f i n l s
  have h : ⇑J=ᵐ[volume.restrict (I.slab i)] fun t => PolynomialModule.eval t Q :=
    (heatPolynomialModule_eval_memLp_Ioc_internal Q _ _ (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp
  exact h.trans (Filter.Eventually.of_forall (planeNVBSelectedSlabFacetPolynomial_spec_internal I M j p x hx f i n l s).2)

/-- Only the selected solution's physical outgoing value enters the
endpoint-complement energy of its polynomial facet jump. -/
theorem planeNVBSelectedSlabFacetJump_endpoint_energy_internal :
    let J := planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    let b := I.cut i.succ
    let h := b-I.cut i.castSucc
    ‖I.endpointComplementProjection i (j+2) (Lp ℝ 2 ((μH[1]).restrict ((a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.faceOpposite l).closedInterior)) J‖^2=
      h/(((j+2:ℕ):ℝ)+1)^2*‖(M i).facetFluxJumpInternal p n l s (PolynomialModule.eval b W)‖^2 := by
  intro J W b h
  let Q := planeNVBSelectedSlabFacetPolynomialInternal I M j p x hx f i n l s
  obtain ⟨hd,hv⟩ := planeNVBSelectedSlabFacetPolynomial_spec_internal I M j p x hx f i n l s
  have he := heatEndpointComplementProjection_polynomial_norm_sq_internal (I.cut i.castSucc) b
    (I.cut_strictMono i.castSucc_lt_succ) (j+2) Q hd
  exact he.trans (congrArg (fun z : (Lp ℝ 2 ((μH[1]).restrict ((a.nodeTriangle ((M i).val.leafNodes.get n)).triangle.faceOpposite l).closedInterior)) => h/(((j+2:ℕ):ℝ)+1)^2*‖z‖^2) (hv b))

end SpaceTimeOptimality.Optimality
