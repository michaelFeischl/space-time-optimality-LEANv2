module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetJumpTransferInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal

/-! A physical Hausdorff-one L² energy bound for a finite collection of
subfaces of one coarse facet, conditional only on their geometric separation. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBCoreFacet_subface_energy_le_internal
    {ι : Type*} [Fintype ι]
    (B : Set NVBPlane) (C U : ι → Set NVBPlane)
    (hC : ∀ z, C z ⊆ B) (hU : ∀ z, U z ⊆ B)
    (hUm : ∀ z, MeasurableSet (U z))
    (hUa : ∀ z, (μH[1]).restrict (C z) = (μH[1]).restrict (U z))
    (hUd : Pairwise fun z w => Disjoint (U z) (U w))
    (g : Lp ℝ 2 ((μH[1]).restrict B)) :
    (∑ z : ι,
      ‖planeNVBSearchCellRestrictLpInternal
        (Measure.restrict_mono_set (μH[1]) (hC z)) ℝ g‖ ^ 2) ≤ ‖g‖ ^ 2 := by
  let η := (μH[1] : Measure NVBPlane)
  let φ := fun x : NVBPlane => ‖g x‖ ^ 2
  let R := fun z : ι => planeNVBSearchCellRestrictLpInternal
    (Measure.restrict_mono_set η (hC z)) ℝ
  have hi : IntegrableOn φ B η := (Lp.memLp g).integrable_norm_pow (p:=2) (by decide)
  have he (z : ι) : ‖R z g‖ ^ 2 = ∫ x in U z, φ x ∂η := by
    have hnorm : ‖R z g‖ ^ 2 = ∫ x in C z, φ x ∂η := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [planeNVBSearchCellRestrictLp_ae_internal
        (Measure.restrict_mono_set η (hC z)) g] with x hx
      change inner ℝ (R z g x) (R z g x) = ‖g x‖ ^ 2
      rw [hx, real_inner_self_eq_norm_sq]
    rw [hnorm]
    change (∫ x, φ x ∂η.restrict (C z)) = ∫ x, φ x ∂η.restrict (U z)
    rw [hUa z]
  have hall : ‖g‖ ^ 2 = ∫ x in B, φ x ∂η := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
  change (∑ z : ι, ‖R z g‖ ^ 2) ≤ _
  simp_rw [he]
  rw [hall, ← integral_iUnion_fintype (s:=U) hUm hUd
    (fun z => hi.mono_set (hU z))]
  exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (iUnion_subset hU))

/-- The physical facet specialization: only separation of distinct relative
edge interiors remains to be supplied by the conforming mesh geometry. -/
theorem planeNVBCoreFacet_physicalSubface_energy_le_internal
    {ι : Type*} [Fintype ι]
    (coarse : TwoDimNVBTriangle) (d : Fin 3)
    (fine : ι → TwoDimNVBTriangle) (j : ι → Fin 3)
    (hface : ∀ z,
      ((fine z).triangle.faceOpposite (j z)).closedInterior ⊆
        (coarse.triangle.faceOpposite d).closedInterior)
    (hdisj : Pairwise fun z w =>
      Disjoint
        (((fine z).triangle.faceOpposite (j z)).closedInterior \
          {((fine z).triangle.faceOpposite (j z)).points 0,
           ((fine z).triangle.faceOpposite (j z)).points 1})
        (((fine w).triangle.faceOpposite (j w)).closedInterior \
          {((fine w).triangle.faceOpposite (j w)).points 0,
           ((fine w).triangle.faceOpposite (j w)).points 1}))
    (g : Lp ℝ 2 ((μH[1]).restrict (coarse.triangle.faceOpposite d).closedInterior)) :
    (∑ z : ι,
      ‖planeNVBSearchCellRestrictLpInternal
        (Measure.restrict_mono_set (μH[1]) (hface z)) ℝ g‖ ^ 2) ≤ ‖g‖ ^ 2 := by
  let C := fun z : ι => ((fine z).triangle.faceOpposite (j z)).closedInterior
  let U := fun z : ι => C z \
    {((fine z).triangle.faceOpposite (j z)).points 0,
     ((fine z).triangle.faceOpposite (j z)).points 1}
  have hUsub (z : ι) :
      U z ⊆ (coarse.triangle.faceOpposite d).closedInterior :=
    (sdiff_subset).trans (hface z)
  have hUm (z : ι) : MeasurableSet (U z) := by
    dsimp only [U, C]
    exact ((fine z).triangle.faceOpposite (j z)).isClosed_closedInterior.measurableSet.diff
      (by measurability)
  have hUa (z : ι) : (μH[1]).restrict (C z) = (μH[1]).restrict (U z) := by
    letI := Measure.nullSingletonClass_hausdorff NVBPlane (show (0 : ℝ) < 1 by norm_num)
    apply Measure.restrict_congr_set
    exact (sdiff_null_ae_eq_self
      ((Set.toFinite _).measure_zero (μH[1]))).symm
  exact planeNVBCoreFacet_subface_energy_le_internal
    (coarse.triangle.faceOpposite d).closedInterior C U hface hUsub hUm hUa hdisj g

end SpaceTimeOptimality.Optimality
