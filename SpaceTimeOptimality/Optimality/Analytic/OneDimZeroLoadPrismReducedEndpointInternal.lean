module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimZeroLoadPrismPolynomialInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRefinedFaceJumpInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatSameEndpointSpaceRestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedCellGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal

/-! At the right endpoint of a trial slab the fine cell Laplacian is the
restriction of the reduced cell Laplacian. Only inherited reduced faces carry a jump. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) (i : Fin Q.time.slabCount)

/-- The right cut value of the actual physical trial in the reduced FE subtype. -/
noncomputable def oneDimRadauSlabReducedEndpointInternal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  exact ⟨(PolynomialModule.eval (Q.time.cut i.succ)
    (oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i)).val,by
      rw [← SetLike.mem_coe,oneDimConformingFESpaceSubmodule_coe]
      exact (oneDimRadauSlabFEPolynomial_right_mem_reduced_internal domain roots tEnd Q p k u i).2⟩

/-- The endpoint Laplacian on a fine cell comes by spatial restriction from its actual reduced parent. -/
theorem oneDimRadauPrism_endpointLaplacian_eq_reduced_internal
    (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let C := Q.reducedCellInternal i T
    let hT := (Q.reducedCellInternal_iff i T C).mp rfl
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let w := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T
      (PolynomialModule.eval (Q.time.cut i.succ) W) =
    oneDimSubcellL2RestrictionInternal C.val T.val hT
      (oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.reducedSpatial i) C w) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro C hT W w
  rw [oneDimFECellLaplacianContinuousLinearInternal_apply,oneDimFECellLaplacianContinuousLinearInternal_apply]
  apply Lp.ext
  exact (oneDimFECellLaplacian_refined_internal p (Q.reducedSpatial_refines_current_internal i)
    w.val (oneDimFE_submodule_mem_internal domain roots p _ w) T C hT).trans
    (oneDimSubcellL2RestrictionInternal_ae _ _ hT _).symm

/-- On old reduced faces the outgoing endpoint jump is the reduced-space jump,
and on artificial interior subdivisions of a reduced cell it vanishes. -/
theorem oneDimRadauPrism_endpointJump_eq_reduced_internal
    (x : {y : ℝ // y ∈ (Q.spatial i).interiorFaceCoordinates}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI := Classical.propDecidable
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let w := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) x
      (PolynomialModule.eval (Q.time.cut i.succ) W) =
      if hx : x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then
        oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.reducedSpatial i) ⟨x.val,hx⟩ w
      else 0 := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W w
  exact oneDimFEFaceJump_refined_internal p (Q.reducedSpatial_refines_current_internal i) w.val
    (oneDimFE_submodule_mem_internal domain roots p _ w) x

end SpaceTimeOptimality.Optimality
