module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetDichotomyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellPolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxJumpInternal

/-! The actual coarse FE field lifted to a fine planar mesh has zero
physical signed normal jump on every fine face within one coarse cell. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- The coarse conforming field itself, with the fine FE certificate
obtained from genuine physical refinement history. -/
noncomputable def PlaneNVBMeshV2.coreFEFineLiftInternal
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q})
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    planeNVBConformingFESubmoduleInternal p N := by
  have hu : u.val ∈ planeNVBConformingFESpace p M := by
    rw [← planeNVBConformingFESubmodule_coe_internal]
    exact u.property
  exact ⟨u.val,by
    change u.val ∈ (planeNVBConformingFESubmoduleInternal p N : Set _)
    rw [planeNVBConformingFESubmodule_coe_internal]
    exact (M.feSpace_subset_of_history_internal N p history) hu⟩

theorem PlaneNVBMeshV2.coreFEFineLift_value_internal
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q})
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    (M.coreFEFineLiftInternal N p history u).val=u.val := rfl

/-- If the two actual fine triangles belong to one unique coarse cell,
their selected full polynomial is identical, so the genuine fine normal
flux-jump class is zero on the physical interior edge. -/
theorem PlaneNVBMeshV2.coreFEFineFacetJump_zero_of_sameParent_internal
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1≤q}) (u : planeNVBConformingFESubmoduleInternal p M)
    (n : Fin N.val.leafNodes.length) (i : Fin 3)
    (k : N.facetNeighborsInternal n i)
    (hsame : M.fineCell_coarseParentInternal N history n =
      M.fineCell_coarseParentInternal N history k.val.1) :
    N.facetFluxJumpInternal p n i k (M.coreFEFineLiftInternal N p history u)=0 := by
  let v := M.coreFEFineLiftInternal N p history u
  let m := M.fineCell_coarseParentInternal N history n
  let q := M.fineCell_coarseParentInternal N history k.val.1
  have h₁ := N.cellPolynomial_eq_of_nestedCell_internal M p n m
    (M.fineCell_coarseParent_contains_internal N history n) v u rfl
  have h₂ := N.cellPolynomial_eq_of_nestedCell_internal M p k.val.1 q
    (M.fineCell_coarseParent_contains_internal N history k.val.1) v u rfl
  have hsamePoly : N.cellPolynomialLinear_internal p _ (List.get_mem _ n) v =
      N.cellPolynomialLinear_internal p _ (List.get_mem _ k.val.1) v := by
    change m=q at hsame
    rw [h₁,h₂,← hsame]
  change planeNVBFacetPolynomialTraceInternal
      (a.nodeTriangle (N.val.leafNodes.get n)) i
      (planeNVBNormalPolynomialLinearInternal
        ((a.nodeTriangle (N.val.leafNodes.get n)).facetOutwardNormalInternal i)
        ((N.cellPolynomialLinear_internal p _ (List.get_mem _ n) v).val -
         (N.cellPolynomialLinear_internal p _ (List.get_mem _ k.val.1) v).val))=0
  rw [hsamePoly,sub_self,map_zero,map_zero]

end SpaceTimeOptimality.Optimality
