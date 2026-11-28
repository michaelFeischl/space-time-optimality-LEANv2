module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalMassPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayAdmissibleInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal

/-! Actual space-time cell mass partition and its reverse-CFL weighted bound. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem normSqIntegral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Lp E 2 μ) :
    ‖g‖^2=∫ x,‖g x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

private theorem endpointNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (b c : ℝ) (h : b<c) (k : ℕ)
    (g : Lp E 2 (volume.restrict (Ioc b c))) :
    ‖heatEndpointComplementProjection E b c h k g‖≤‖g‖ := by
  change ‖((heatEndpointZeroTemporalPolynomialSubmodule E b c h k)ᗮ).starProjection g‖≤_
  exact ((heatEndpointZeroTemporalPolynomialSubmodule E b c h k)ᗮ).norm_starProjection_apply_le g

/-- Restricting an actual H-valued Bochner field to all spatial cells
preserves exactly its total squared L² mass. -/
theorem PlaneNVBMeshV2.slabCellMassPartition_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) {μ : Measure ℝ}
    (w : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 μ) :
    (∑ n : Fin M.val.leafNodes.length,
      ‖(M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)).compLp w‖^2)=‖w‖^2 := by
  let R (n : Fin M.val.leafNodes.length) :=
    M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
  let d (n : Fin M.val.leafNodes.length) (t : ℝ) := ‖R n (w t)‖^2
  have hi (n) : Integrable (d n) μ :=
    ((R n).comp_memLp' (Lp.memLp w)).integrable_norm_pow (p:=2) (by decide)
  have he (n) : ‖(R n).compLp w‖^2=∫ t,d n t ∂μ := by
    rw [normSqIntegral]
    apply integral_congr_ae
    filter_upwards [(R n).coeFn_compLp w] with t ht
    exact congrArg (fun x => ‖x‖^2) ht
  change (∑ n,‖(R n).compLp w‖^2)=_
  simp_rw [he]
  rw [← integral_finsetSum _ (fun n _ => hi n),normSqIntegral]
  apply integral_congr_ae
  exact .of_forall fun t => M.localMassPartition_internal (w t)

/-- On an admissible mesh, both actual cell weights for an arbitrary
time-dependent H field are bounded by reverse CFL with coefficient one. -/
theorem PlaneNVBSpaceTimeMeshV2.slabCellWeightedEnergy_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (hP : P.IsAdmissibleInternal Cg Cr) (i : Fin P.time.slabCount) (k : ℕ)
    (w : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (P.time.slab i))) :
    (∑ n : Fin (P.spatial i).val.leafNodes.length,
      let h := (a.nodeTriangle ((P.spatial i).val.leafNodes.get n)).estimatorSizeInternal
      let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal P.time P.spatial i).val.leafNodes.get
        (planeNVBReducedCellIndexInternal P.time P.spatial i n))).estimatorSizeInternal
      let v := ((P.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n)).compLp w
      h^2*‖v‖^2+(H^2-h^2)*‖P.time.endpointComplementProjection i k _ v‖^2) ≤
      Cr.val*P.time.slabLength i*‖w‖^2 := by
  let N := P.spatial i
  let D := planeNVBReducedSpatialInternal P.time P.spatial i
  let R (n : Fin N.val.leafNodes.length) := N.cellL2RestrictionInternal _ (List.get_mem _ n)
  let v (n : Fin N.val.leafNodes.length) := (R n).compLp w
  let h (n : Fin N.val.leafNodes.length) := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
  let H (n : Fin N.val.leafNodes.length) := (a.nodeTriangle (D.val.leafNodes.get
    (planeNVBReducedCellIndexInternal P.time P.spatial i n))).estimatorSizeInternal
  have point (n : Fin N.val.leafNodes.length) :
      h n^2*‖v n‖^2+(H n^2-h n^2)*‖P.time.endpointComplementProjection i k _ (v n)‖^2 ≤
      Cr.val*P.time.slabLength i*‖v n‖^2 := by
    let t := a.nodeTriangle (D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial i n))
    have ht : t.triangle.closedInterior∈D.val.cells := List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩
    have cfl : H n^2≤Cr.val*P.time.slabLength i :=
      (Real.sq_sqrt t.area_pos_internal.le).trans_le
        (t.area_le_diam_sq_internal.trans
          ((div_le_self (sq_nonneg _) (by norm_num : (1:ℝ)≤2)).trans (hP.2 i _ ht)))
    have sizes := planeNVBReducedCell_size_internal P.time P.spatial i n
    have sqs : h n^2≤H n^2 := pow_le_pow_left₀ sizes.1.le sizes.2 2
    have contract : ‖P.time.endpointComplementProjection i k _ (v n)‖≤‖v n‖ := by
      exact endpointNorm _ _ (P.time.cut_strictMono i.castSucc_lt_succ) k (v n)
    have sqc := pow_le_pow_left₀ (norm_nonneg _) contract 2
    calc
      _ ≤ h n^2*‖v n‖^2+(H n^2-h n^2)*‖v n‖^2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left sqc (sub_nonneg.mpr sqs))
      _ = H n^2*‖v n‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right cfl (sq_nonneg _)
  calc
    _ ≤ ∑ n,Cr.val*P.time.slabLength i*‖v n‖^2 := Finset.sum_le_sum fun n _ => point n
    _ = Cr.val*P.time.slabLength i*(∑ n,‖v n‖^2) := (Finset.mul_sum ..).symm
    _ = _ := congrArg (Cr.val*P.time.slabLength i*·) (N.slabCellMassPartition_internal w)

end SpaceTimeOptimality.Optimality
