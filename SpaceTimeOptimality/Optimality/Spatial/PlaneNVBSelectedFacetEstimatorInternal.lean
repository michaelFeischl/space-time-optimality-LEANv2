module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectedSlabFacetJumpInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetInteriorInternal

/-! The complete facet sum in the spatial indicator of an actual selected
planar Radau solve, on one actual space-time prism. -/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount) (n : Fin (M i).val.leafNodes.length)

/-- Sum over the three physical facets and their mesh-derived opposite
owners. The cardinality theorem gives one term for an interior edge and
zero terms for a boundary edge of the current triangle. -/
noncomputable def planeNVBSelectedFacetEstimatorSqInternal : ℝ :=
  let h := (a.nodeTriangle ((M i).val.leafNodes.get n)).estimatorSizeInternal
  let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
    (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
  ∑ l : Fin 3, ∑ s : (M i).facetNeighborsInternal n l,
    let J := planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s
    h*‖J‖^2+(H-h)*‖I.endpointComplementProjection i (j+2) _ J‖^2

theorem planeNVBSelectedFacetEstimatorSq_nonneg_internal :
    0≤planeNVBSelectedFacetEstimatorSqInternal I M j p x hx f i n := by
  obtain ⟨hp,hle⟩ := planeNVBReducedCell_size_internal I M i n
  exact Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun s _ =>
    add_nonneg (mul_nonneg hp.le (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))

/-- The outgoing endpoint correction of every interior edge can equivalently
be evaluated on the physical right trace of the selected finite-element solution. -/
theorem planeNVBSelectedFacetEstimatorSq_endpoint_internal :
    let h := (a.nodeTriangle ((M i).val.leafNodes.get n)).estimatorSizeInternal
    let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
    let b := I.cut i.succ
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    planeNVBSelectedFacetEstimatorSqInternal I M j p x hx f i n =
      ∑ l : Fin 3, ∑ s : (M i).facetNeighborsInternal n l,
        (h*‖planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s‖^2+
          (H-h)*((b-I.cut i.castSucc)/(((j+2:ℕ):ℝ)+1)^2*
            ‖(M i).facetFluxJumpInternal p n l s (PolynomialModule.eval b W)‖^2)) := by
  intro h H b W
  unfold planeNVBSelectedFacetEstimatorSqInternal
  dsimp only
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro s _
  rw [planeNVBSelectedSlabFacetJump_endpoint_energy_internal I M j p x hx f i n l s]

end SpaceTimeOptimality.Optimality
