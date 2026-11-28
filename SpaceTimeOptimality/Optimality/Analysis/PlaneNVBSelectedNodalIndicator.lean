module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBResidualRadauMoments
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeMeshV2

/-! Weighted Gauss–Radau samples of the spatial residual of the selected
planar solution. The final node uses the outgoing spatial size. -/

@[expose] public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {d : ℕ // 1≤d}) (j : ℕ)
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
variable (x : SpatialH10 n₂ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))

/-- The squared spatial estimate in one active cell at a physical Radau node
uses its volume residual and all its directed interior face jumps. -/
noncomputable def selectedNodalSpatialIndicatorSq
    (i : Fin Q.time.slabCount) (l : Fin (j+2)) (n : Fin (Q.spatial i).val.leafNodes.length) : ℝ :=
  let I := Q.time
  let M := Q.spatial i
  let t := I.rightRadauNode i j l
  let B := planeNVBProjectedTimeFELiftInternal I Q.spatial j p x hx f i
  let F := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
  let red := planeNVBReducedSpatialInternal I Q.spatial i
  let parent := planeNVBReducedCellIndexInternal I Q.spatial i n
  let length := if l=Fin.last (j+1) then (a.nodeTriangle (red.val.leafNodes.get parent)).estimatorSizeInternal
    else (a.nodeTriangle (M.val.leafNodes.get n)).estimatorSizeInternal
  let cell := M.facetCellResidualInternal p n (PolynomialModule.eval t B) (PolynomialModule.eval t F)
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val.value.val
  length^2*‖cell‖^2 + ∑ d : Fin 3,∑ s : M.facetNeighborsInternal n d,
    length*‖M.facetFluxJumpInternal p n d s (PolynomialModule.eval t B)‖^2

/-- Pooling every weighted nodal volume and jump term costs only the
time-degree factor, uniformly in the outgoing-to-active mesh ratio. -/
theorem sum_selectedNodalSpatialIndicatorSq_le :
    (∑ i,∑ l,(Q.time.rightRadauSelectedPhysicalRuleAllInternal i j).weight l*
      ∑ n,Q.selectedNodalSpatialIndicatorSq p j x hx f i l n) ≤
    ((j:ℝ)+3)^2*∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hx f i n).val := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro n _
  let B := planeNVBProjectedTimeFELiftInternal Q.time Q.spatial j p x hx f i
  have h := Q.radau_prism_spatial_samples p j i ⟨B,
    planeNVBProjectedTimeFELift_mem_slabTrial_internal Q.time Q.spatial p i j x hx f⟩ f n
  exact h.trans_eq (congrArg (fun e : NNReal => ((j:ℝ)+3)^2*e.val)
    (planeNVBFEPrismSpatialIndicatorSq_selected_internal Q.time Q.spatial j p x hx f i n))

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
