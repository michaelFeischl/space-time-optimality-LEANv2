module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfSpaceIBPInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOppositeNormalsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianBridgeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientPolynomialInternal

/-! A physical triangle boundary integral for a smooth function
compactly supported inside a two-cell patch. Only the common edge
contributes, with the true outward unit normal and Hausdorff arclength. -/

public section

open Set Filter MeasureTheory Metric Polynomial
open scoped Topology RealInnerProductSpace NNReal

namespace SpaceTimeOptimality.Optimality

private theorem interior_other {T V : Set NVBPlane} {x : NVBPlane}
    (hc : IsClosed T) (hx : x∉T) (hp : x∈interior (T∪V)) : x∈interior V := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.isOpen_compl.mem_nhds hx,mem_interior_iff_mem_nhds.mp hp] with y hy hm
  exact hm.resolve_left hy

private theorem coord_strict (t : TwoDimNVBTriangle) {x : NVBPlane} (hx : x∈interior t.triangle.closedInterior) (i : Fin 3) :
    0<t.facetBasisInternal.coord i x := by
  have h : interior t.triangle.closedInterior={y | ∀ j,0<t.facetBasisInternal.coord j y} :=
    (congrArg interior t.triangle.convexHull_eq_closedInterior.symm).trans t.facetBasisInternal.interior_convexHull
  exact (h ▸ hx : x∈{y | ∀ j,0<t.facetBasisInternal.coord j y}) i

private theorem normal_frame (A B N : NVBPlane) (hAB : A≠B) (hn : ‖N‖=1) (hN : inner ℝ (B-A) N=0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ NVBPlane,b 0=(dist A B)⁻¹ • (B-A) ∧ b 1=N := by
  let U := (dist A B)⁻¹ • (B-A)
  have hd := dist_pos.mpr hAB
  have hu : ‖U‖=1 := by simp [U,norm_smul,Real.norm_eq_abs,←dist_eq_norm,dist_comm B A,hd.ne']
  have ho : inner ℝ U N=0 := by simp [U,real_inner_smul_left,hN]
  have ho' : inner ℝ N U=0 := (real_inner_comm U N).trans ho
  have hon : Orthonormal ℝ (![U,N] : Fin 2→NVBPlane) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hu,hn,ho,ho']
  have hsp := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [NVBPlane])
  refine ⟨OrthonormalBasis.mk hon hsp.ge,?_,?_⟩ <;> simp [OrthonormalBasis.coe_mk,U]

/-- One physical cell’s signed boundary integration formula for scalar
directional derivatives. Neighbor conformity and the compact interior
support exclude its other two edges. -/
theorem TwoDimNVBTriangle.facetFlux_smoothScalar_internal (t v : TwoDimNVBTriangle) (i j : Fin 3)
    (hm : range (t.triangle.faceOpposite i).points=range (v.triangle.faceOpposite j).points)
    (hi : t.triangle.closedInterior∩v.triangle.closedInterior=(t.triangle.faceOpposite i).closedInterior)
    (F : NVBPlane→ℝ) (hc : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (hs : tsupport F⊆interior (t.triangle.closedInterior∪v.triangle.closedInterior)) (e : NVBPlane) :
    (∫ x in t.triangle.closedInterior,fderiv ℝ F x e)=
      inner ℝ (t.facetOutwardNormalInternal i) e * ∫ x,F x ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior := by
  let edge := t.triangle.faceOpposite i
  let A := edge.points 0
  let B := edge.points 1
  let N := t.facetOutwardNormalInternal i
  let L := dist A B
  have hd : A≠B := edge.independent.injective.ne (by decide)
  have hL : 0<L := dist_pos.mpr hd
  have hA := (t.facetOutwardNormal_support_internal i).2 A (edge.point_mem_closedInterior 0)
  have hoff (x : NVBPlane) : inner ℝ (x-A) N= -t.triangle.height i*t.facetBasisInternal.coord i x := by
    rw [←t.facet_normal_signed_coord_internal]
    change inner ℝ (x-A) N=inner ℝ (x-t.triangle.altitudeFoot i) N
    rw [show x-A=(x-t.triangle.altitudeFoot i)-(A-t.triangle.altitudeFoot i) by abel,inner_sub_left,hA,sub_zero]
  have hBN : inner ℝ (B-A) N=0 := by
    rw [hoff,t.facetBasis_coord_face_internal i B (edge.point_mem_closedInterior 1),mul_zero]
  obtain ⟨b,hb₀,hb₁⟩ := normal_frame A B N hd (t.facetOutwardNormal_norm_internal i) hBN
  let H := {x : NVBPlane | inner ℝ (x-A) N≤0}
  let T := t.triangle.closedInterior
  let V := v.triangle.closedInterior
  have hneg := t.facet_opposite_vertex_negative_internal v i j hm hi
  have side x := t.facet_coord_proportional_internal v i j hm x
  have hhe x : x∈H ↔ 0≤t.facetBasisInternal.coord i x := by
    change inner ℝ (x-A) N≤0 ↔ _
    rw [hoff,neg_mul,neg_nonpos,mul_nonneg_iff_of_pos_left (t.triangle.height_pos i)]
  have hleft : T⊆H := fun x hx => (hhe x).mpr (t.facetBubble_coord_bounds_internal hx i).1
  have patchLeft (x) (hx : x∈interior (T∪V)) (h : x∈H) : x∈T := by
    by_contra hn
    have hv := coord_strict v (interior_other t.triangle.isClosed_closedInterior hn hx) j
    rw [side] at hv
    exact (not_lt_of_ge (hhe x|>.mp h)) (neg_of_mul_pos_right hv hneg.le)
  have onEdge (x) (hx : x∈tsupport F) (h : inner ℝ (x-A) N=0) : x∈edge.closedInterior := by
    have ht := patchLeft x (hs hx) h.le
    have hv : x∈V := by
      by_contra hn
      have hi' := coord_strict t (interior_other v.triangle.isClosed_closedInterior hn ((union_comm T V) ▸ hs hx)) i
      exact (ne_of_lt (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (t.triangle.height_pos i)) hi')) ((hoff x).symm.trans h)
    exact hi ▸ (show x∈T∩V from ⟨ht,hv⟩)
  have hH : MeasurableSet H :=
    (isClosed_le (Continuous.inner (continuous_id.sub continuous_const) continuous_const) continuous_const).measurableSet
  have hdom : (∫ x in H,fderiv ℝ F x e)=∫ x in T,fderiv ℝ F x e := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hH hleft
    intro x hx
    have h : x∉tsupport F := fun h => hx.2 (patchLeft x (hs h) hx.1)
    simp [fderiv_of_notMem_tsupport ℝ h]
  have hhalf := planeNVBFacetFlux_halfSpace_internal b A F hc hk e
  simp only [hb₀,hb₁] at hhalf
  let G := fun s : ℝ => F (AffineMap.lineMap A B s)
  have hline s : A+s • (L⁻¹ • (B-A))=AffineMap.lineMap A B (L⁻¹*s) := by
    rw [AffineMap.lineMap_apply_module',smul_smul,mul_comm]; abel
  have hmG : (∫ s,G s)=∫ s in Icc (0:ℝ) 1,G s := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs'
    change F (AffineMap.lineMap A B s)=0
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hN : inner ℝ (AffineMap.lineMap A B s-A) N=0 := by
      rw [AffineMap.lineMap_apply_module']
      simp [real_inner_smul_left,hBN]
    have hE := onEdge _ h hN
    change _∈(t.triangle.faceOpposite i).closedInterior at hE
    rw [t.facet_closedInterior_eq_segment_internal,segment_eq_image_lineMap] at hE
    exact hs' ((AffineMap.lineMap_injective ℝ hd).mem_set_image.mp hE)
  have hInt : (∫ s : ℝ,F (A+s • (L⁻¹ • (B-A))))=∫ x,F x ∂(μH[1]).restrict edge.closedInterior := by
    simp_rw [hline]
    change (∫ s : ℝ,G (L⁻¹*s))=_
    have hμ : (μH[1]).restrict edge.closedInterior=planeNVBEdgeMeasureInternal A B := (t.facet_measure_internal i).1
    rw [Measure.integral_comp_inv_mul_left,hμ,planeNVBEdgeMeasure_integral_internal A B F hc.continuous.stronglyMeasurable,abs_of_pos hL,hmG]
  rw [←hdom]
  exact hhalf.trans (congrArg (inner ℝ N e * ·) hInt)


/-- Passage to the same continuous face representative on the boundary
and its almost-everywhere weak derivative in the volume. -/
theorem TwoDimNVBTriangle.facetFlux_approxScalar_internal (t v : TwoDimNVBTriangle) (i j : Fin 3)
    (hm : range (t.triangle.faceOpposite i).points=range (v.triangle.faceOpposite j).points)
    (hi : t.triangle.closedInterior∩v.triangle.closedInterior=(t.triangle.faceOpposite i).closedInterior)
    {D : TopologicalSpace.Opens NVBPlane} (φ : ℕ→TestFunction D ℝ ⊤) (ψ : NVBPlane→ℝ) (hψ : Continuous ψ)
    (hs : ∀ n,tsupport (φ n)⊆interior (t.triangle.closedInterior∪v.triangle.closedInterior))
    {A : ℝ} {K : ℝ≥0} (ha : ∀ n x,‖φ n x‖≤A) (hk : ∀ n,LipschitzWith K (φ n))
    (hl : ∀ᵐ x ∂volume,∀ᶠ n : ℕ in atTop,⇑(φ n)=ᶠ[𝓝 x] ψ)
    (F : NVBPlane→ℝ) (hF : ContDiff ℝ 1 F) (e : NVBPlane) :
    let T := t.triangle.closedInterior
    let ν := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
    (∫ x in T,ψ x*fderiv ℝ F x e+F x*fderiv ℝ ψ x e) =
      inner ℝ (t.facetOutwardNormalInternal i) e * ∫ x,ψ x*F x ∂ν := by
  intro T ν
  let Z := fun n x => φ n x*fderiv ℝ F x e+F x*fderiv ℝ (φ n : NVBPlane→ℝ) x e
  let Y := fun x => ψ x*fderiv ℝ F x e+F x*fderiv ℝ ψ x e
  let : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.mpr t.triangle.isCompact_closedInterior.measure_ne_top
  let : IsFiniteMeasure ν := ⟨(t.facet_measure_internal i).2.2.2⟩
  have hdc : Continuous (fun x => fderiv ℝ F x e) := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD n : Continuous (fun x => fderiv ℝ (φ n : NVBPlane→ℝ) x e) :=
    ((φ n).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hZ n : Continuous (Z n) := ((φ n).continuous.mul hdc).add (hF.continuous.mul (hD n))
  obtain ⟨B,hB⟩ := t.triangle.isCompact_closedInterior.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨C,hC⟩ := t.triangle.isCompact_closedInterior.exists_bound_of_continuousOn hdc.continuousOn
  have posA : 0≤A := (norm_nonneg _).trans (ha 0 0)
  have hVlim : Tendsto (fun n => ∫ x in T,Z n x) atTop (𝓝 (∫ x in T,Y x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => A*C+B*(K*‖e‖))
      (fun n => (hZ n).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem t.triangle.isClosed_closedInterior.measurableSet] with x hx
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      have hb := (fderiv ℝ (φ n : NVBPlane→ℝ) x).le_opNorm e
      have hd := mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (x₀:=x) (hk n)) (norm_nonneg e)
      exact add_le_add (mul_le_mul (ha n x) (hC x hx) (norm_nonneg _) posA)
        (mul_le_mul (hB x hx) (hb.trans hd) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx)))
    · filter_upwards [ae_restrict_of_ae (s:=T) hl] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      change ψ x*_ + _*fderiv ℝ ψ x e = φ n x*_+_*fderiv ℝ (φ n : NVBPlane→ℝ) x e
      rw [hn.eq_of_nhds,hn.fderiv_eq]
  obtain ⟨B',hB'⟩ := (t.triangle.faceOpposite i).isCompact_closedInterior.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hElim : Tendsto (fun n => ∫ x,φ n x*F x ∂ν) atTop (𝓝 (∫ x,ψ x*F x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => A*B')
      (fun n => ((φ n).continuous.mul hF.continuous).aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem (μ:=μH[1]) (t.triangle.faceOpposite i).isClosed_closedInterior.measurableSet] with x hx
      change ‖φ n x * F x‖ ≤ A*B'
      rw [norm_mul]; exact mul_le_mul (ha n x) (hB' x hx) (norm_nonneg _) posA
    · exact Eventually.of_forall fun x => (planeNVBFacetFlux_pointwiseLimit_internal (fun n => ⇑(φ n)) ψ hk hψ hl x).mul_const _
  have smooth (n : ℕ) : (∫ x in T,Z n x)=inner ℝ (t.facetOutwardNormalInternal i) e * ∫ x,φ n x*F x ∂ν := by
    have hd n x : fderiv ℝ (fun y => φ n y*F y) x e=Z n x := by
      rw [fderiv_fun_mul ((φ n).contDiff.differentiable (by simp) x) (hF.differentiable (by simp) x)]
      simp [Z,smul_eq_mul]
    have h := t.facetFlux_smoothScalar_internal v i j hm hi (fun y => φ n y*F y)
      (((φ n).contDiff.of_le (by simp)).mul hF) (φ n).hasCompactSupport.mul_right (tsupport_mul_subset_left.trans (hs n)) e
    simpa only [hd] using h
  exact tendsto_nhds_unique hVlim ((hElim.const_mul _).congr (fun n => (smooth n).symm))

end SpaceTimeOptimality.Optimality
