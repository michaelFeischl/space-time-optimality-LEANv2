module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetResidualPairingInternal

/-! Uniform fixed-time efficiency for a single actual interior facet. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem scalar_eff {α C D h v j x y z w g : ℝ}
    (hα : 0<α) (hC : 0<C) (hD : 1≤D) (hh : 0≤h) (hv : 0≤v) (hj : 0≤j)
    (hshape : h^2≤D*v) (mass : α*j^2≤x*w+y*w+z*g)
    (hw : w^2≤C*h*j^2) (hg : h*g^2≤C*j^2) :
    h*j^2 ≤ (3*C*D/α^2)*(z^2+h^2*x^2+v*y^2) := by
  have hD₀ : 0≤D := zero_le_one.trans hD
  by_cases hz : j=0
  · rw [hz]; simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    positivity
  have hj' : 0<j^2 := sq_pos_of_ne_zero hz
  have hm := pow_le_pow_left₀ (mul_nonneg hα.le (sq_nonneg j)) mass 2
  have hs : (x*w+y*w+z*g)^2≤3*((x*w)^2+(y*w)^2+(z*g)^2) := by
    nlinarith only [sq_nonneg (x*w-y*w),sq_nonneg (x*w-z*g),sq_nonneg (y*w-z*g)]
  have hsum : h*((x*w)^2+(y*w)^2+(z*g)^2) ≤ C*j^2*(h^2*x^2+h^2*y^2+z^2) := calc
    _ = (h*(x^2+y^2))*w^2 + z^2*(h*g^2) := by ring
    _ ≤ (h*(x^2+y^2))*(C*h*j^2)+z^2*(C*j^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
    _ = _ := by ring
  have hdom : h^2*x^2+h^2*y^2+z^2≤D*(z^2+h^2*x^2+v*y^2) := by
    have h₁ := mul_le_mul_of_nonneg_right hshape (sq_nonneg y)
    have h₂ := mul_le_mul_of_nonneg_right hD (add_nonneg (sq_nonneg z) (mul_nonneg (sq_nonneg h) (sq_nonneg x)))
    linarith only [h₁,h₂]
  have bound : (h*j^2*α^2)*j^2 ≤ (3*C*D*(z^2+h^2*x^2+v*y^2))*j^2 := calc
    _ = h*(α*j^2)^2 := by ring
    _ ≤ h*(3*((x*w)^2+(y*w)^2+(z*g)^2)) := mul_le_mul_of_nonneg_left (hm.trans hs) hh
    _ = 3*(h*((x*w)^2+(y*w)^2+(z*g)^2)) := by ring
    _ ≤ 3*(C*j^2*(h^2*x^2+h^2*y^2+z^2)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 3*(C*j^2*(D*(z^2+h^2*x^2+v*y^2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdom (by positivity)) (by norm_num)
    _ = _ := by ring
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos hα)).mpr (le_of_mul_le_mul_right bound hj')

private theorem cell_pair_bound {η μ : Measure NVBPlane} (hμ : μ≤η) (R : Lp ℝ 2 μ)
    (W : Lp ℝ 2 η) (ψ : NVBPlane→ℝ) (hw : ⇑W =ᵐ[μ] ψ) :
    |∫ x,R x*ψ x ∂μ|≤‖R‖*‖W‖ := by
  let wl := ((Lp.memLp W).mono_measure hμ).toLp W
  have he : ⇑wl=ᵐ[μ] ψ := ((Lp.memLp W).mono_measure hμ).coeFn_toLp.trans hw
  have hnorm : ‖wl‖≤‖W‖ := by
    rw [Lp.norm_toLp,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp W).eLpNorm_lt_top.ne (eLpNorm_mono_measure W hμ)
  have hh : (∫ x,R x*ψ x ∂μ)=inner ℝ R wl := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [hx,mul_comm]
  rw [hh]
  exact (abs_real_inner_le_norm R wl).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

/-- The jump of the actual FE state on its actual facet is controlled by
the localized gradient energy of the Riesz representative of the
computed global residual and by the two area-weighted cell residual
norms. All constants precede meshes, facets, states and pivot values. -/
theorem exists_shape_uniform_facetFluxJump_residualEfficiency (p : {m : ℕ // 1≤m}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ K : ℝ,0<K ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (b : planeNVBConformingFESubmoduleInternal p M)
      (f d : SpatialL2 ⟨2,by decide⟩ Ω),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let T := t.triangle.closedInterior
      let V := v.triangle.closedInterior
      let jump := M.facetFluxJumpInternal p n i k b
      let R (m) := M.facetCellResidualInternal p m b f d
      let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      let U := (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω)).symm L
      let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω U
      Real.sqrt (volume.real T)*‖jump‖^2 ≤
        K*((∫ x in T∪V,‖DG x‖^2 ∂volume.restrict (Ω : Set NVBPlane)) +
          volume.real T*‖R n‖^2 + volume.real V*‖R k.val.1‖^2) := by
  let α := oneDimBubbleMassConstantInternal (p.val-1)
  have hα : 0<α := oneDimBubbleMassConstant_pos_internal _
  obtain ⟨C,hC,pair⟩ := exists_shape_uniform_facetFluxJump_globalResidualPair p σ hσ
  let S := Real.sqrt σ
  have hS : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hσ
  have hS₀ : 0<S := zero_lt_one.trans_le hS
  refine ⟨3*C*S^4/α^2,by positivity,?_⟩
  intro Ω r a hb hshape
  specialize pair a hshape
  let geom := fun (z : PlaneNVBNode r) => (a.nodeTriangle z).edge_area_comparison (zero_lt_one.trans_le hσ) (hshape z)
  intro M n i k b f d t v T V jump R L U DG
  let patch := T∪V
  let h := Real.sqrt (volume.real T)
  let hv := Real.sqrt (volume.real V)
  let η := volume.restrict (Ω : Set NVBPlane)
  have hpatch : MeasurableSet patch := t.triangle.isClosed_closedInterior.measurableSet.union v.triangle.isClosed_closedInterior.measurableSet
  obtain ⟨ψ,w,_,hs,_,hw,hg,hwBound,hgBound,_,hm,he,_⟩ := pair M n i k b
  let W : Lp ℝ 2 η := w.value.val
  let G : Lp NVBPlane 2 η := SpatialH10.gradient ⟨2,by decide⟩ Ω w
  let Z := ((Lp.memLp DG).indicator hpatch.nullMeasurableSet).toLp (patch.indicator (⇑DG))
  have hlocal := planeNVBLocalDualRiesz_bound_internal Ω patch hpatch (planeNVBFacetDualResidualInternal Ω f d b.val) w
  have hzero : ∀ᵐ x ∂η,x∉patch → G x=0 := by
    filter_upwards [hg] with x hx
    intro ho
    have ht : x∉tsupport ψ := fun h => ho (hs h)
    rw [hx]
    simp [gradient,fderiv_of_notMem_tsupport ℝ ht]
  have hdual : |L w|≤‖Z‖*‖G‖ := hlocal hzero
  have hz : ‖Z‖^2=∫ x in patch,‖DG x‖^2 ∂η := planeNVBLocalDualRiesz_patchNormSq_internal Ω patch hpatch (planeNVBFacetDualResidualInternal Ω f d b.val)
  have hc (m : Fin M.val.leafNodes.length) :
      |∫ x in (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior,R m x*ψ x|≤‖R m‖*‖W‖ := by
    have hle := a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get m)
    exact cell_pair_bound hle (R m) W ψ (hw.filter_mono (ae_mono hle))
  have mass : α*‖jump‖^2≤‖R n‖*‖W‖+‖R k.val.1‖*‖W‖+‖Z‖*‖G‖ := by
    have eqn := he f d
    have hm' := hm.trans_eq eqn
    have h₁ := (le_abs_self _).trans (hc n)
    have h₂ := (le_abs_self _).trans (hc k.val.1)
    apply hm'.trans
    rw [sub_eq_add_neg]
    exact add_le_add (add_le_add h₁ h₂) ((neg_le_abs _).trans hdual)
  let edge := t.triangle.faceOpposite i
  let A := edge.points 0
  let B := edge.points 1
  have hab : A≠B := edge.independent.injective.ne (by decide)
  have matchE := ((M.facetNeighbors_mem_internal n i k.val).mp k.property).2
  have inclusion (s : TwoDimNVBTriangle) (j : Fin 3) : range (s.triangle.faceOpposite j).points⊆range s.triangle.points := by
    rw [Affine.Simplex.range_faceOpposite_points]
    exact image_subset_range _ _
  have am (j : Fin 2) : edge.points j∈range t.triangle.points := inclusion t i ⟨j,rfl⟩
  have bm (j : Fin 2) : edge.points j∈range v.triangle.points := inclusion v k.val.2 (matchE ▸ (show edge.points j∈range edge.points from ⟨j,rfl⟩))
  have h₁ := (geom _ A B (am 0) (am 1) hab).1
  have h₂ := (geom _ A B (bm 0) (bm 1) hab).2
  have ht : h≤S*(S*hv) := h₁.trans (mul_le_mul_of_nonneg_left h₂ hS₀.le)
  have sh : h^2≤S^4*volume.real V := by
    have hx := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    have hvs : hv^2=volume.real V := Real.sq_sqrt v.area_pos_internal.le
    calc
      _ ≤ (S*(S*hv))^2 := hx
      _ = S^4*hv^2 := by ring
      _ = _ := by rw [hvs]
  have h1 : 1≤S^4 := one_le_pow₀ hS
  have res := scalar_eff hα hC h1 (Real.sqrt_nonneg _) v.area_pos_internal.le (norm_nonneg jump) sh mass hwBound hgBound
  have eT : h^2=volume.real T := Real.sq_sqrt t.area_pos_internal.le
  rwa [hz,eT] at res

theorem PlaneNVBInitialV2.facetFluxJump_residualEfficiency_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {m : ℕ // 1≤m}) :
    ∃ K : ℝ,0<K ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (b : planeNVBConformingFESubmoduleInternal p M)
      (f d : SpatialL2 ⟨2,by decide⟩ Ω),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let T := t.triangle.closedInterior
      let V := v.triangle.closedInterior
      let jump := M.facetFluxJumpInternal p n i k b
      let R (m) := M.facetCellResidualInternal p m b f d
      let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
      let U := (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω)).symm L
      let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω U
      Real.sqrt (volume.real T)*‖jump‖^2 ≤
        K*((∫ x in T∪V,‖DG x‖^2 ∂volume.restrict (Ω : Set NVBPlane)) +
          volume.real T*‖R n‖^2 + volume.real V*‖R k.val.1‖^2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_facetFluxJump_residualEfficiency p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
