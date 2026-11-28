module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectedSlabFacetJumpInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxOrientationInternal

/-! Physical arclength-time energy of an interior facet of the selected
planar solution, independent of the order of its two owners. -/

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

/-- Space-time norm is the iterated Lebesgue/arclength integral of the
squared difference of the two genuine polynomial normal derivatives. -/
theorem planeNVBSelectedSlabFacetJump_normSq_integral_internal :
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    let B := a.nodeTriangle ((M i).val.leafNodes.get n)
    let N := B.facetOutwardNormalInternal l
    let q := fun (m : Fin (M i).val.leafNodes.length) (t : ℝ) =>
      ((M i).cellPolynomialLinear_internal p _ (List.get_mem _ m) (PolynomialModule.eval t W)).val
    ‖planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s‖^2=
      ∫ t, ∫ y, (deriv (fun c : ℝ => MvPolynomial.eval (fun z => y z+c*N z) (q n t)) 0-
        deriv (fun c : ℝ => MvPolynomial.eval (fun z => y z+c*N z) (q s.val.1 t)) 0)^2
        ∂(μH[1]).restrict (B.triangle.faceOpposite l).closedInterior ∂volume.restrict (I.slab i) := by
  intro W B N q
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planeNVBSelectedSlabFacetJump_ae_internal I M j p x hx f i n l s] with t he
  rw [he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(M i).facetFluxJump_ae_internal p n l s (PolynomialModule.eval t W)] with y hy
  rw [Real.inner_apply,hy,sq]

/-- The same physical jump energy is obtained from either oriented incidence. -/
theorem planeNVBSelectedSlabFacetJump_normSq_swap_internal :
    ‖planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i s.val.1 s.val.2
      ((M i).facetReverseNeighborInternal n l s)‖^2=
      ‖planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s‖^2 := by
  let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [planeNVBSelectedSlabFacetJump_ae_internal I M j p x hx f i s.val.1 s.val.2
    ((M i).facetReverseNeighborInternal n l s),planeNVBSelectedSlabFacetJump_ae_internal I M j p x hx f i n l s] with t h₁ h₂
  rw [h₁,h₂,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  exact (M i).facetFluxJump_normSq_swap_internal p n l s (PolynomialModule.eval t W)

end SpaceTimeOptimality.Optimality
