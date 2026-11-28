module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal

/-! The two volume terms of the planar spatial indicator are dominated by
the L² energy of a residual on a containing coarse triangle.  The reduced
endpoint scale is taken from the actual reduced mesh. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem weighted_endpoint_le (c d b u e : ℝ)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (he : 0 ≤ e) (heu : e ≤ u) :
    c ^ 2 * u ^ 2 + (d ^ 2 - c ^ 2) * e ^ 2 ≤ b ^ 2 * u ^ 2 := by
  have h₁ := pow_le_pow_left₀ hc hcd 2
  have h₂ := pow_le_pow_left₀ (le_trans hc hcd) hdb 2
  have h₃ := pow_le_pow_left₀ he heu 2
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃),
    mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg u)]

private theorem endpoint_projection_norm_le
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (hab : a < b) (k : ℕ)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    ‖heatEndpointComplementProjection Z a b hab k g‖ ≤ ‖g‖ := by
  change ‖((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ).starProjection g‖ ≤ _
  exact ((heatEndpointZeroTemporalPolynomialSubmodule Z a b hab k)ᗮ).norm_starProjection_apply_le g

theorem planeNVBCoreResidual_volume_transfer_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (i : Fin I.slabCount) (k : ℕ) (B : TwoDimNVBTriangle)
    {ι : Type*} [Fintype ι]
    (n : ι ↪ Fin (M i).val.leafNodes.length)
    (hcore : ∀ z : ι,
      (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal I M i (n z)))).triangle.closedInterior ⊆
        B.triangle.closedInterior)
    (w : Lp (Lp ℝ 2 (volume.restrict B.triangle.closedInterior)) 2
      (volume.restrict (I.slab i))) :
    (∑ z : ι,
      let l := n z
      let C := a.nodeTriangle ((M i).val.leafNodes.get l)
      let D := a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal I M i l))
      let R := planeNVBSearchCellRestrictLpInternal
        (Measure.restrict_mono_set volume
          ((planeNVBReducedCell_contains_internal I M i l).trans (hcore z))) ℝ
      let v := R.compLp w
      C.estimatorSizeInternal ^ 2 * ‖v‖ ^ 2 +
        (D.estimatorSizeInternal ^ 2 - C.estimatorSizeInternal ^ 2) *
          ‖I.endpointComplementProjection i k _ v‖ ^ 2)
      ≤ B.estimatorSizeInternal ^ 2 * ‖w‖ ^ 2 := by
  let C := fun z : ι => a.nodeTriangle ((M i).val.leafNodes.get (n z))
  let D := fun z : ι => a.nodeTriangle
    ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i (n z)))
  let hsub := fun z : ι => (planeNVBReducedCell_contains_internal I M i (n z)).trans (hcore z)
  let R := fun z : ι => planeNVBSearchCellRestrictLpInternal
    (Measure.restrict_mono_set volume (hsub z)) ℝ
  let v := fun z : ι => (R z).compLp w
  have hc (z : ι) : (D z).estimatorSizeInternal ≤ B.estimatorSizeInternal :=
    Real.sqrt_le_sqrt (measureReal_mono (hcore z)
      B.triangle.isCompact_closedInterior.measure_ne_top)
  have hB : 0 ≤ B.estimatorSizeInternal := Real.sqrt_nonneg _
  have hpoint (z : ι) :
      (C z).estimatorSizeInternal ^ 2 * ‖v z‖ ^ 2 +
        ((D z).estimatorSizeInternal ^ 2 - (C z).estimatorSizeInternal ^ 2) *
          ‖I.endpointComplementProjection i k _ (v z)‖ ^ 2 ≤
        B.estimatorSizeInternal ^ 2 * ‖v z‖ ^ 2 := by
    have hp : ‖I.endpointComplementProjection i k _ (v z)‖ ≤ ‖v z‖ := by
      exact endpoint_projection_norm_le _ _ (I.cut_strictMono i.castSucc_lt_succ) k (v z)
    have h := planeNVBReducedCell_size_internal I M i (n z)
    exact weighted_endpoint_le _ _ _ _ _ h.1.le h.2 (hc z)
      (norm_nonneg _) hp
  have hsum := (M i).searchCell_subprism_energy_le_internal n B
    (fun z => hsub z) w
  have hnorm (z : ι) : ‖v z‖ ^ 2 =
      ∫ t, ‖(R z) (w t)‖ ^ 2 ∂volume.restrict (I.slab i) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(R z).coeFn_compLp w] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  have hsum' : (∑ z : ι, ‖v z‖ ^ 2) ≤ ‖w‖ ^ 2 := by
    simpa only [hnorm] using hsum
  calc
    _ ≤ ∑ z : ι, B.estimatorSizeInternal ^ 2 * ‖v z‖ ^ 2 :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = B.estimatorSizeInternal ^ 2 * (∑ z : ι, ‖v z‖ ^ 2) := by rw [Finset.mul_sum]
    _ ≤ B.estimatorSizeInternal ^ 2 * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsum' (sq_nonneg _)

end SpaceTimeOptimality.Optimality
