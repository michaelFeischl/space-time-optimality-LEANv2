module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedFEInterpolation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedCellEnergyEstimate
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLeafEnergyPartition
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBVertexPatchSum
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialInterpolation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal

/-! The planar shape-uniform marked spatial Scott–Zhang estimate
with actual simultaneous polynomial reproduction on the prescribed leaves. -/

public section

open Set MeasureTheory TopologicalSpace Metric Filter

namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

/-- One coefficient, chosen after the spatial degree and the common
shape bound, works for all bounded planar Lipschitz domains, initial
forests, meshes, and subsets of physical leaves. -/
theorem exists_planar_marked_spatial_interpolation (p : {d : ℕ // 1≤d}) (σ : ℝ) (hs : 0<σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
      (∀ i : Fin M.val.leafNodes.length, let K := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
        diam K^2 ≤ σ*volume.real K) → M.HasMarkedSpatialInterpolation p C := by
  classical
  obtain ⟨H,hH,localest⟩ := exists_uniform_marked_cell_estimate p σ hs
  let W := 3*(σ*volume.real (closedBall (0:NVBPlane) 1))
  have hW : 0≤W := by dsimp [W]; positivity
  let C := Real.sqrt (2*(H*W))+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro Ω r a hb M shape S
  let marks := S.image M.val.leafNodes.get
  obtain ⟨L,rep,exactness⟩ := M.exists_marked_fe_interpolation_reproducing S p
  let V := spatialH10ValueContinuousInternal n₂ Ω
  let J := L.comp V
  refine ⟨J,?_,fun u hu n hn => exactness u hu n hn⟩
  have energy := M.bound_of_smooth_leaf_energy p J (H*W) (mul_nonneg hH.le hW)
  have all : ∀ w : SpatialH10 n₂ Ω, M.fullInvDiameterMassNormInternal (w.value.val-(J w).val.value.val)+‖J w‖ ≤
      Real.sqrt (2*(H*W))*‖w‖ := by
    apply energy
    intro w φ hw f K
    let μ := volume.restrict (Ω : Set NVBPlane)
    let q := fun i : Fin M.val.leafNodes.length => M.markedCellPolynomial marks p.property (M.val.leafNodes.get i) w.value.val
    refine ⟨q,?_,?_⟩
    · intro i
      apply ((rep w.value.val).filter_mono (ae_mono (M.leaf_volume_restrict_le_domain_internal _ (List.get_mem _ i)))).trans
      filter_upwards [ae_restrict_mem (a.nodeTriangle (M.val.leafNodes.get i)).triangle.isClosed_closedInterior.measurableSet] with x hx
      exact M.markedPolynomialField_eq_on_cell marks p.property _ _ (List.get_mem _ i) x hx
    · have hp : (fun x => (show Lp ℝ 2 μ from w.value.val) x) =ᵐ[μ] f := by
        rw [show w.value.val=(spatialSmoothGraph n₂ Ω φ).1 from congrArg Prod.fst hw]
        exact (f.continuous.memLp_of_hasCompactSupport (μ:=μ) (p:=2) f.hasCompactSupport).coeFn_toLp
      let g := fun i : Fin M.val.leafNodes.length => ∫ x in K i,‖fderiv ℝ (f : NVBPlane → ℝ) x‖^2
      have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => localest M shape marks f w.value.val hp i)
      have sum := M.sum_vertexPatchSum_le hs shape g (fun _ => integral_nonneg fun _ => sq_nonneg _)
      apply total.trans
      rw [← Finset.mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left sum hH.le
  intro w
  exact (all w).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg w))

/-- Every compatible planar initial forest supplies the unmarked spatial
Scott–Zhang family on all its conforming descendants. -/
theorem planeNVB_localScottZhangFamily {Ω : Opens NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {d : ℕ // 1≤d}) : PlaneNVBLocalScottZhangFamilyInternal a p := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_uniform_diam_area_internal
  obtain ⟨C,hC,family⟩ := exists_planar_marked_spatial_interpolation p σ (zero_lt_one.trans_le hσ)
  exact planeNVB_localScottZhang_of_markedSpatialInterpolation p hC
    (fun M => family M (fun n => (shape (M.val.leafNodes.get n)).2))

end SpaceTimeOptimality.Optimality
