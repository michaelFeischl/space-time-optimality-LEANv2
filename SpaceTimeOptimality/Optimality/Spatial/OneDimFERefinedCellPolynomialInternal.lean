module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimInitialProjectionRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition

/-! Restricting the same finite element to a finer spatial mesh preserves
the polynomial and its elementwise Laplacian on every actual descendant. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
  {P U : OneDimForestMesh domain roots}

/-- A finer positive-length leaf meeting the interior of a coarse leaf in
its interior lies entirely in that coarse leaf. -/
theorem OneDimForestMesh.subset_of_refines_overlap_internal (href : P.Refines U)
    (J : {v : SpatialInterval // v ∈ U.cells}) (T : {v : SpatialInterval // v ∈ P.cells})
    {x : ℝ} (hxJ : x ∈ Ioo J.val.left J.val.right) (hxT : x ∈ Ioo T.val.left T.val.right) :
    J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell := by
  obtain ⟨C,hC,hs⟩ := href J.val J.property
  have hends := (J.val.oneDimClosedCell_subset_iff_endpoints C).mp hs
  have he : C = T.val := by
    by_contra hne
    exact P.cells_interior_disjoint C T.val hC T.property hne x
      ⟨hends.1.trans_lt hxJ.1,hxJ.2.trans_le hends.2⟩ hxT
  rwa [← he]

/-- The selected polynomial on a physical descendant is exactly the old
polynomial, since it represents the same global L² class there. -/
theorem oneDimFECellPolynomial_refined_internal
    (p : {q : ℕ // 1 ≤ q}) (href : P.Refines U)
    (u : SpatialH10 ⟨1,by decide⟩ domain.openDomain) (hu : u ∈ oneDimConformingFESpace domain roots p P)
    (J : {v : SpatialInterval // v ∈ U.cells}) (T : {v : SpatialInterval // v ∈ P.cells})
    (hs : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell) :
    oneDimFECellPolynomial domain roots p U u (oneDimConformingFESpace_subset_of_refines p href hu) J =
      oneDimFECellPolynomial domain roots p P u hu T := by
  symm
  apply (oneDimFECellPolynomial_iff domain roots p U u _ J _).mpr
  exact ((oneDimFECellPolynomial_iff domain roots p P u hu T _).mp rfl).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hs))

/-- Both elementwise second derivatives have the same values on the physical
child almost everywhere for the child's restricted Lebesgue measure. -/
theorem oneDimFECellLaplacian_refined_internal
    (p : {q : ℕ // 1 ≤ q}) (href : P.Refines U)
    (u : SpatialH10 ⟨1,by decide⟩ domain.openDomain) (hu : u ∈ oneDimConformingFESpace domain roots p P)
    (J : {v : SpatialInterval // v ∈ U.cells}) (T : {v : SpatialInterval // v ∈ P.cells})
    (hs : J.val.oneDimClosedCell ⊆ T.val.oneDimClosedCell) :
    ⇑(oneDimFECellLaplacianLpInternal domain roots p U u (oneDimConformingFESpace_subset_of_refines p href hu) J)
      =ᵐ[volume.restrict J.val.oneDimClosedCell] ⇑(oneDimFECellLaplacianLpInternal domain roots p P u hu T) := by
  have hpoly := oneDimFECellPolynomial_refined_internal p href u hu J T hs
  have hf := oneDimFECellLaplacianLpInternal_ae domain roots p U u (oneDimConformingFESpace_subset_of_refines p href hu) J
  have hc := (oneDimFECellLaplacianLpInternal_ae domain roots p P u hu T).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hs))
  simpa only [oneDimFECellLaplacianPolynomialInternal,hpoly] using hf.trans (by
    simpa only [oneDimFECellLaplacianPolynomialInternal,hpoly] using hc.symm)

end SpaceTimeOptimality.Optimality
