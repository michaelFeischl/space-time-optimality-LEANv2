module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellDisjointResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectorWeightComparisonInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalQuasiInterpolationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFESelectedResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetEnergyTransferInternal

/-! The physical volume pairing in spatial reliability at a Radau node.
The residual is given on the active triangles. The test can be interpolated
on a coarser mesh at the right endpoint. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})
local notation "H₂" => SpatialL2 n₂ Ω

/-- Subdividing each coarse triangle and retaining its weight can only
decrease the inverse-area-weighted mass of the test. -/
theorem PlaneNVBMeshV2.nodal_subcell_mass (M N : Mesh)
    (parent : Fin N.val.leafNodes.length → Fin M.val.leafNodes.length)
    (sub : ∀ n,(a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior)
    (w : H₂) :
    (∑ n, (volume.real (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior)⁻¹ *
      ‖N.cellL2RestrictionInternal _ (List.get_mem _ n) w‖^2) ≤ (M.fullInvAreaMassNormInternal w)^2 := by
  classical
  let area (m : Fin M.val.leafNodes.length) := volume.real (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior
  let fine n := N.cellL2RestrictionInternal _ (List.get_mem _ n) w
  let coarse m := M.cellL2RestrictionInternal _ (List.get_mem _ m) w
  have pos m : 0<area m := (a.nodeTriangle (M.val.leafNodes.get m)).area_pos_internal
  have bound (m : Fin M.val.leafNodes.length) : (∑ n : {n // parent n=m}, ‖fine n.val‖^2) ≤ ‖coarse m‖^2 := by
    let n : {n // parent n=m} ↪ Fin N.val.leafNodes.length := ⟨Subtype.val,Subtype.val_injective⟩
    let C := a.nodeTriangle (M.val.leafNodes.get m)
    have inside (z : {n // parent n=m}) : (a.nodeTriangle (N.val.leafNodes.get (n z))).triangle.closedInterior ⊆
        C.triangle.closedInterior := by
      have h := sub z.val
      rw [z.property] at h
      exact h
    have eq (z : {n // parent n=m}) : fine z.val =
        planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set volume (inside z)) ℝ (coarse m) := by
      apply Lp.ext
      let hμ := Measure.restrict_mono_set volume (inside z)
      filter_upwards [N.cellL2Restriction_ae_internal _ (List.get_mem _ z.val) w,
        (M.cellL2Restriction_ae_internal _ (List.get_mem _ m) w).filter_mono (ae_mono hμ),
        planeNVBSearchCellRestrictLp_ae_internal hμ (coarse m)] with x hn hm hr
      exact hn.trans (hm.symm.trans hr.symm)
    simp_rw [eq]
    exact N.searchCell_subregion_energy_le_internal n C inside (coarse m)
  change (∑ n, (area (parent n))⁻¹ * ‖fine n‖^2) ≤ (Real.sqrt (∑ m,(area m)⁻¹*‖coarse m‖^2))^2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun m _ => mul_nonneg (inv_nonneg.mpr (pos m).le) (sq_nonneg _))),
    ←Fintype.sum_fiberwise parent (fun n => (area (parent n))⁻¹*‖fine n‖^2)]
  apply Finset.sum_le_sum
  intro m _
  calc
    _ = (area m)⁻¹ * ∑ z : {n // parent n=m}, ‖fine z.val‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => by rw [z.property])
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound m) (inv_nonneg.mpr (pos m).le)

/-- The dual volume pairing over the actual fine triangles with the area of
their interpolation cell, on interior stages or the final stage alike. -/
theorem PlaneNVBMeshV2.nodal_volume_pairing (M N : Mesh)
    (parent : Fin N.val.leafNodes.length → Fin M.val.leafNodes.length)
    (sub : ∀ n,(a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior)
    (R : (n : Fin N.val.leafNodes.length) → Lp ℝ 2 (volume.restrict
      (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior)) (w : H₂) :
    |∑ n,inner ℝ (R n) (N.cellL2RestrictionInternal _ (List.get_mem _ n) w)| ≤
      Real.sqrt (∑ n,volume.real (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior *
        ‖R n‖^2) * M.fullInvAreaMassNormInternal w := by
  let A n := volume.real (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior
  let W n := N.cellL2RestrictionInternal _ (List.get_mem _ n) w
  let u n := Real.sqrt (A n)*‖R n‖
  let v n := (Real.sqrt (A n))⁻¹*‖W n‖
  have pos n : 0<A n := (a.nodeTriangle (M.val.leafNodes.get (parent n))).area_pos_internal
  have prod n : ‖R n‖*‖W n‖=u n*v n := by
    dsimp only [u,v]
    field_simp [(Real.sqrt_pos.mpr (pos n)).ne']
  have hu n : (u n)^2=A n*‖R n‖^2 := by simp only [u,mul_pow,Real.sq_sqrt (pos n).le]
  have hv n : (v n)^2=(A n)⁻¹*‖W n‖^2 := by simp only [v,mul_pow,inv_pow,Real.sq_sqrt (pos n).le]
  have test : Real.sqrt (∑ n,(v n)^2) ≤ M.fullInvAreaMassNormInternal w := by
    simp only [hv]
    exact (Real.sqrt_le_sqrt (M.nodal_subcell_mass N parent sub w)).trans_eq
      (Real.sqrt_sq (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ n,|inner ℝ (R n) (W n)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ n,u n*v n := Finset.sum_le_sum fun n _ => (abs_real_inner_le_norm (R n) (W n)).trans_eq (prod n)
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt _ u v).trans (by
      simp only [hu]
      exact mul_le_mul_of_nonneg_left test (Real.sqrt_nonneg _))


variable [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]

/-- A single interpolant on the node's mesh bounds the true volume
functional for all active partitions and all cell residuals. -/
theorem PlaneNVBInitialV2.nodal_interpolated_volume (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (p : {d : ℕ // 1≤d}) (hJ : PlaneNVBLocalScottZhangFamilyInternal a p) :
    ∃ C : ℝ,0<C ∧ ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      ∃ J : SpatialH10 n₂ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
      ∀ (N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (parent : Fin N.val.leafNodes.length → Fin M.val.leafNodes.length)
        (_ : ∀ n,(a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
          (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior)
        (R : (n : Fin N.val.leafNodes.length) → Lp ℝ 2 (volume.restrict
          (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior)) (v : SpatialH10 n₂ Ω),
        let w := v.value.val-(J v).val.value.val
        |∑ n,inner ℝ (R n) (N.cellL2RestrictionInternal _ (List.get_mem _ n) w)| ≤
          Real.sqrt (∑ n,volume.real (a.nodeTriangle (M.val.leafNodes.get (parent n))).triangle.closedInterior *
            ‖R n‖^2) * (C*‖v‖) := by
  obtain ⟨σ,hσ,compare⟩ := a.exists_fullMassWeightComparison_internal
  obtain ⟨L,hL,family⟩ := hJ
  refine ⟨Real.sqrt σ*L,mul_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le hσ)) hL,?_⟩
  intro M
  obtain ⟨J,estimate⟩ := family M
  refine ⟨J,?_⟩
  intro N parent sub R v w
  have eq := M.fullInvDiameterMassNorm_eq_internal w
  have diam : M.fullInvDiameterMassNormInternal w ≤ L*‖v‖ :=
    eq.le.trans ((le_add_of_nonneg_right (norm_nonneg (J v))).trans (estimate v))
  exact (M.nodal_volume_pairing N parent sub R w).trans (mul_le_mul_of_nonneg_left
    (((compare M w).2.trans (mul_le_mul_of_nonneg_left diam (Real.sqrt_nonneg _))).trans_eq (mul_assoc ..).symm)
    (Real.sqrt_nonneg _))

/-- The selected projected-load Radau residual has identical action on a
test and its difference from any conforming value on the node's own mesh. -/
theorem planeNVB_selected_nodal_residual_subtract {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → Mesh) (j : ℕ) (p : {q : ℕ // 1≤q})
    (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp H₂ 2 (volume.restrict (Ioo 0 T.val))) (i : Fin I.slabCount) (l : Fin (j+2)) :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose i
    let τ := I.rightRadauNode i j l
    let g := PolynomialModule.eval τ (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
    let d := (PolynomialModule.eval τ (heatPolynomialModuleDerivativeInternal P)).value.val
    let u := PolynomialModule.eval τ P
    let residual := fun v : SpatialH10 n₂ Ω =>
      inner ℝ g v.value.val - inner ℝ d v.value.val -
        inner ℝ (SpatialH10.gradient n₂ Ω u) (SpatialH10.gradient n₂ Ω v)
    ∀ (v : SpatialH10 n₂ Ω) (z : planeNVBConformingFESubmoduleInternal p
      (if l=Fin.last (j+1) then planeNVBReducedSpatialInternal I M i else M i)),
      residual v=residual (v-z.val) := by
  intro P τ g d u residual v z
  have eqSlab := ((planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose_spec.1.choose_spec.2 i).1
  have member : z.val∈(if l=Fin.last (j+1) then
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal I M i)
      else planeNVBConformingFESubmoduleInternal p (M i)) := by
    split <;> rename_i h <;> simpa only [h,↓reduceIte] using z.property
  have ortho : inner ℝ d z.val.value.val+
      inner ℝ (SpatialH10.gradient n₂ Ω u) (SpatialH10.gradient n₂ Ω z.val) = inner ℝ g z.val.value.val :=
    eqSlab.2.2.2.2 l z.val member
  have value : (v-z.val).value.val=v.value.val-z.val.value.val := rfl
  have grad : SpatialH10.gradient n₂ Ω (v-z.val) = SpatialH10.gradient n₂ Ω v - SpatialH10.gradient n₂ Ω z.val := by
    simp only [←spatialH10GradientLinear_apply,map_sub]
  simp only [residual,value,grad,inner_sub_right]
  linarith only [ortho]


omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- A compactly supported smooth Dirichlet function has zero arclength
trace on any mesh side without a neighboring triangle. -/
theorem PlaneNVBMeshV2.smooth_trace_zero_on_boundary_facet (M : Mesh)
    (n : Fin M.val.leafNodes.length) (i : Fin 3) (empty : ¬(M.facetNeighborsInternal n i).Nonempty)
    (φ : TestFunction Ω ℝ ⊤) :
    (φ : NVBPlane→ℝ) =ᵐ[(μH[1]).restrict ((a.nodeTriangle (M.val.leafNodes.get n)).triangle.faceOpposite i).closedInterior]
      (fun _ => 0) := by
  classical
  let T := fun k : Fin M.val.leafNodes.length => a.nodeTriangle (M.val.leafNodes.get k)
  let t := T n
  let edge := t.triangle.faceOpposite i
  rw [t.facet_measure_openEdge_internal i]
  have measurable : MeasurableSet (openSegment ℝ (edge.points 0) (edge.points 1)) := by
    rw [openSegment_eq_image_lineMap]
    exact (AffineMap.lineMap_continuous.measurableEmbedding (AffineMap.lineMap_injective ℝ (edge.independent.injective.ne (by decide)))).measurableSet_image' measurableSet_Ioo
  apply (ae_restrict_mem (μ:=μH[1]) measurable).mono
  intro z hz
  by_contra hs
  have hΩ : z∈(Ω : Set NVBPlane) := φ.tsupport_subset (subset_tsupport _ hs)
  have avoid (m : Fin M.val.leafNodes.length) : ∀ᶠ y in nhds z,m≠n → y∉(T m).triangle.closedInterior := by
    by_cases h : m=n
    · exact Filter.Eventually.of_forall fun _ ne => (ne h).elim
    have hnot : z∉(T m).triangle.closedInterior := by
      intro inside
      obtain ⟨j,hj⟩ := M.facetNeighbors_of_openEdge_mem_internal n m (Ne.symm h) i hz inside
      exact empty ⟨(m,j),hj⟩
    have ev : ∀ᶠ y in nhds z,y∉(T m).triangle.closedInterior :=
      (T m).triangle.isClosed_closedInterior.isOpen_compl.mem_nhds hnot
    exact ev.mono fun _ hy _ => hy
  have cover : ∀ x∈(Ω : Set NVBPlane),∃ m : Fin M.val.leafNodes.length,x∈(T m).triangle.closedInterior := by
    intro x hx
    have h := subset_closure hx
    rw [←M.val.leafNodes_closed_cells_cover] at h
    obtain ⟨v,hv⟩ := mem_iUnion.mp h
    obtain ⟨hv,hx⟩ := mem_iUnion.mp hv
    obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hv
    exact ⟨m,hx⟩
  have hinside : z∈interior t.triangle.closedInterior := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Ω.isOpen.mem_nhds hΩ,Filter.eventually_all.mpr avoid] with x hx ha
    obtain ⟨m,hm⟩ := cover x hx
    by_cases h : m=n
    · subst m
      exact hm
    · exact (ha m h hm).elim
  rw [←t.triangle.convexHull_eq_closedInterior] at hinside
  change z∈interior (convexHull ℝ (range t.facetBasisInternal)) at hinside
  rw [AffineBasis.interior_convexHull] at hinside
  have hc := hinside i
  have he : z∈edge.closedInterior := by
    rw [t.facet_closedInterior_eq_segment_internal i]
    exact (openSegment_subset_segment ..) hz
  rw [t.facetBasis_coord_face_internal i z he] at hc
  exact (lt_irrefl _ hc)


omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- The square of a smooth trace, summed over distinct fine subedges of
one coarse side, is bounded by the entire physical coarse trace mass. -/
theorem PlaneNVBMeshV2.smooth_trace_subfaces (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
    PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path → PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (m : Fin M.val.leafNodes.length) (i : Fin 3) (φ : TestFunction Ω ℝ ⊤) :
    (∑ z : M.coreBoundaryFacetFiberInternal N history m i,
      ∫ x,φ x^2 ∂(μH[1]).restrict ((a.nodeTriangle (N.val.leafNodes.get z.val.val.1)).triangle.faceOpposite z.val.val.2.1).closedInterior)
      ≤ ∫ x,φ x^2 ∂(μH[1]).restrict ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite i).closedInterior := by
  let C := ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite i).closedInterior
  let μ := (μH[1]).restrict C
  let : IsFiniteMeasure μ := ⟨((a.nodeTriangle (M.val.leafNodes.get m)).facet_measure_internal i).2.2.2⟩
  have hm : MemLp (φ : NVBPlane→ℝ) 2 μ := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  let g := hm.toLp _
  have coarse : ‖g‖^2=∫ x,φ x^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    change inner ℝ (g x) (g x)=φ x^2
    simp only [show g x=φ x from hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  let E := M.coreBoundaryFacetFiberInternal N history m i
  let B (z : E) := ((a.nodeTriangle (N.val.leafNodes.get z.val.val.1)).triangle.faceOpposite z.val.val.2.1).closedInterior
  have sub (z : E) : B z ⊆ C := by
    have h := M.coreBoundaryFacetChoice_contains_internal N history m z.val
    rw [z.property] at h
    exact h
  let R (z : E) := planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) (sub z)) ℝ
  have fine (z : E) : ‖R z g‖^2 = ∫ x,φ x^2 ∂(μH[1]).restrict (B z) := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have hμ := Measure.restrict_mono_set (μH[1]) (sub z)
    filter_upwards [planeNVBSearchCellRestrictLp_ae_internal hμ g,hm.coeFn_toLp.filter_mono (ae_mono hμ)] with x hr hg
    change inner ℝ (R z g x) (R z g x)=φ x^2
    simp only [show R z g x=φ x from hr.trans hg,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  change (∑ z : E,∫ x,φ x^2 ∂(μH[1]).restrict (B z)) ≤ ∫ x,φ x^2 ∂μ
  simp_rw [←fine,←coarse]
  exact M.coreBoundaryFacetFiber_energy_le_internal N history m i g


omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- Signed integrable densities split exactly over the closed physical
elements, whose interfaces have planar volume zero. -/
theorem PlaneNVBMeshV2.sum_cell_integrals (M : Mesh) (F : NVBPlane→ℝ)
    (hi : IntegrableOn F (Ω : Set NVBPlane) volume) :
    (∑ n : Fin M.val.leafNodes.length,∫ x in (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior,F x)
    = ∫ x in (Ω : Set NVBPlane),F x := by
  let K (n : Fin M.val.leafNodes.length) := (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
  let U n := interior (K n)
  have ae n : U n =ᵐ[volume] K n := by
    have cv : Convex ℝ (K n) := by
      unfold K
      rw [←Affine.Simplex.convexHull_eq_closedInterior]
      exact convex_convexHull _ _
    exact interior_ae_eq_of_null_frontier (cv.addHaar_frontier volume)
  have sub n : U n ⊆ (Ω : Set NVBPlane) := (M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ n)).2
  have cov : (⋃ n,U n) =ᵐ[volume] (Ω : Set NVBPlane) := by
    filter_upwards [ae_all_iff.mpr ae] with x hx
    constructor
    · exact fun h => iUnion_subset sub h
    · intro h
      have hc := M.val.leafNodes_closed_cells_cover.symm ▸ subset_closure h
      obtain ⟨z,hz,hk⟩ := mem_iUnion₂.mp hc
      obtain ⟨n,rfl⟩ := List.mem_iff_get.mp hz
      exact mem_iUnion.mpr ⟨n,(hx n).mpr hk⟩
  have dis : Pairwise (fun m n => Disjoint (U m) (U n)) := by
    intro m n ne
    apply Set.disjoint_left.mpr
    intro x hm hn
    exact ne (M.cell_containers_eq_internal (K m∩K n) ⟨x,by rw [interior_inter];exact ⟨hm,hn⟩⟩
      m n inter_subset_left inter_subset_right)
  change (∑ n,∫ x in K n,F x)=_
  calc
    _ = ∑ n,∫ x in U n,F x := Finset.sum_congr rfl fun n _ => setIntegral_congr_set (ae n).symm
    _ = _ := (integral_iUnion_fintype (s:=U) (fun _ => isOpen_interior.measurableSet) dis
      (fun n => hi.mono_set (sub n))).symm.trans (setIntegral_congr_set cov)


omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
/-- All fine interfaces that cross between coarse triangles are counted
under their two owning coarse faces with the corresponding side's weight. -/
theorem PlaneNVBMeshV2.nodal_trace_charge_refined (M N : Mesh) (history : ∀ z : PlaneNVBNode r,
    PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path → PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path)
    (φ : TestFunction Ω ℝ ⊤) :
    let owner := M.fineCell_coarseParentInternal N history
    let cross := {e : N.directedFacetIndexInternal // owner e.1≠owner e.2.2.val.1}
    let size m := (a.nodeTriangle (M.val.leafNodes.get m)).estimatorSizeInternal
    (∑ z : cross,(size (owner z.val.1))⁻¹*
      ∫ x,φ x^2 ∂(μH[1]).restrict ((a.nodeTriangle (N.val.leafNodes.get z.val.1)).triangle.faceOpposite z.val.2.1).closedInterior) ≤
      ∑ m : Fin M.val.leafNodes.length,∑ i : Fin 3,(size m)⁻¹*
        ∫ x,φ x^2 ∂(μH[1]).restrict ((a.nodeTriangle (M.val.leafNodes.get m)).triangle.faceOpposite i).closedInterior := by
  classical
  intro owner cross size
  let mass (e : N.directedFacetIndexInternal) := ∫ x,φ x^2 ∂(μH[1]).restrict
    ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior
  let which (z : cross) := owner z.val.1
  let trans (m : Fin M.val.leafNodes.length) :
      {z : cross // which z=m} ≃ M.coreBoundaryDirectedFacetIndexInternal N history m :=
    { toFun := fun z => ⟨z.val.val,z.property,fun h => z.val.property (z.property.trans h.symm)⟩
      invFun := fun z => ⟨⟨z.val,fun h => z.property.2 (h.symm.trans z.property.1)⟩,z.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Fintype.sum_fiberwise which (fun z => (size (owner z.val.1))⁻¹*mass z.val)]
  apply Finset.sum_le_sum
  intro m _
  calc
    _ = (size m)⁻¹* ∑ z : {z : cross // which z=m},mass z.val.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by change (size (which z.val))⁻¹*_=_; rw [z.property]
    _ = (size m)⁻¹* ∑ z : M.coreBoundaryDirectedFacetIndexInternal N history m,mass z.val := by
      congr 1
      exact (trans m).sum_comp (fun z => mass z.val)
    _ = ∑ i : Fin 3,(size m)⁻¹*∑ z : M.coreBoundaryFacetFiberInternal N history m i,mass z.val.val := by
      have byFace : (∑ z : M.coreBoundaryDirectedFacetIndexInternal N history m,mass z.val)=
          ∑ i : Fin 3,∑ z : M.coreBoundaryFacetFiberInternal N history m i,mass z.val.val :=
        (Fintype.sum_fiberwise (M.coreBoundaryFacetChoiceInternal N history m) (fun z => mass z.val)).symm
      rw [byFace,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (M.smooth_trace_subfaces N history m i φ)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))

end SpaceTimeOptimality.Optimality
