module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauDifferenceFieldsInternal

/-! The exact zero-data difference-trial estimator controls changing the physical
solution on any fixed interval-mesh patch. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

private theorem weighted_sub (I : TimePartition tEnd) (i : Fin I.slabCount) (k : ℕ) (a b : ℝ)
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (g f : Lp Z 2 (volume.restrict (I.slab i))) :
    I.weightedEndpointFieldInternal i k a b g - I.weightedEndpointFieldInternal i k a b f =
      I.weightedEndpointFieldInternal i k a b (g-f) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact (smul_sub _ _ _).symm
  · change Real.sqrt (b-a) • I.endpointComplementProjection i k Z g - Real.sqrt (b-a) • I.endpointComplementProjection i k Z f = Real.sqrt (b-a) • (I.endpointComplementProjection i k Z (g-f))
    rw [map_sub,smul_sub]

/-- The entire absolute change on any spatial patch is at most the spatial
estimator of the difference trial with zero load; the difference is constructed
in the fine trial space with its original physical function. -/
theorem oneDimRadauSpatialIndicator_differenceTrial_internal
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (v u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k, e.val.val = v.val.val-u.val.val ∧
      ∀ M : Finset Q.PrismTag,
        let η := fun w l t => (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k w t.1 (Q.cellAtPrismTagInternal t) l).val
        |Real.sqrt (∑ t : M, η v f t.val) - Real.sqrt (∑ t : M, η u f t.val)| ≤ Real.sqrt (∑ t : M, η e 0 t.val) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  obtain ⟨e,hg,hrep,hpoly⟩ := oneDimRadauTrial_difference_internal Q p k v u
  let F := fun w f (q : Q.PrismTag) => oneDimRadauSpatialEstimatorFieldInternal Q p k w q.1 (Q.cellAtPrismTagInternal q) f
  have hfield (q : Q.PrismTag) : F v f q - F u f q = F e 0 q := by
    let i := q.1
    let T := Q.cellAtPrismTagInternal q
    let C := (Q.reducedCellInternal i T).val
    let h := T.val.right-T.val.left
    let H := C.right-C.left
    let r := fun w l => oneDimRadauPrismResidualInternal domain roots tEnd Q p k w i T l
    let j := fun w => oneDimRadauCellFaceFieldInternal Q p k w i T
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change Q.time.weightedEndpointFieldInternal i k.val (h^2) (H^2) (r v f) -
        Q.time.weightedEndpointFieldInternal i k.val (h^2) (H^2) (r u f) = _ 
      have hr : r v f-r u f = r e 0 := oneDimRadauPrismResidual_difference_internal Q p k v u e i T f hrep (hpoly i)
      exact (weighted_sub Q.time i k.val (h^2) (H^2) (r v f) (r u f)).trans
        (congrArg (Q.time.weightedEndpointFieldInternal i k.val (h^2) (H^2)) hr)
    · apply PiLp.ext
      intro x
      change Q.time.weightedEndpointFieldInternal i k.val h H (j v x) -
        Q.time.weightedEndpointFieldInternal i k.val h H (j u x) = _
      have hj : j v x - j u x = j e x := oneDimRadauFaceJump_difference_internal Q p k v u e i _ hrep
      exact (weighted_sub Q.time i k.val h H (j v x) (j u x)).trans
        (congrArg (Q.time.weightedEndpointFieldInternal i k.val h H) hj)
  refine ⟨e,hg,?_⟩
  intro M η
  have hr := oneDimRadauSpatialIndicator_patch_reverse_triangle_internal Q p k u v f M
  refine hr.trans_eq (congrArg Real.sqrt (Finset.sum_congr rfl ?_))
  intro t _
  exact (congrArg (fun z => ‖z‖^2) (hfield t.val)).trans
    (oneDimRadauSpatialEstimatorField_norm_sq_internal Q p k e t.val.1 (Q.cellAtPrismTagInternal t.val) 0)

end SpaceTimeOptimality.Optimality
