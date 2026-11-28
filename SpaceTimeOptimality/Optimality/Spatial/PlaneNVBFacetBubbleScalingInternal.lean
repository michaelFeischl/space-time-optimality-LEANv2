module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBShapeBound
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleReferenceScalingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleShapeScalingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleH10Internal

/-! Uniform physical volume and gradient bounds on the actual
Dirichlet witness for the two-cell normal flux jump. -/

public section

open Set MeasureTheory TopologicalSpace Polynomial Classical
open scoped NNReal RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem norm_sq_two_cells {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T V D : Set NVBPlane) (hT : IsCompact T) (hV : IsCompact V) (F G : NVBPlane→E) (hF : Continuous F) (hG : Continuous G)
    (u : Lp E 2 (volume.restrict D))
    (hu : ⇑u =ᵐ[volume.restrict D] fun x => if x∈T then F x else if x∈V then G x else 0) :
    ‖u‖^2 ≤ (∫ x in T,‖F x‖^2)+(∫ x in V,‖G x‖^2) := by
  let f := fun x => ‖F x‖^2
  let g := fun x => ‖G x‖^2
  have hi : Integrable (T.indicator f) volume := (integrable_indicator_iff hT.measurableSet).mpr
    ((hF.norm.pow 2).continuousOn.integrableOn_compact hT)
  have hj : Integrable (V.indicator g) volume := (integrable_indicator_iff hV.measurableSet).mpr
    ((hG.norm.pow 2).continuousOn.integrableOn_compact hV)
  have hn x : 0≤T.indicator f x := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hn' x : 0≤V.indicator g x := indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hh : ∀ᵐ x ∂volume.restrict D, ‖u x‖^2 ≤ T.indicator f x+V.indicator g x := by
    filter_upwards [hu] with x hx
    by_cases ht : x∈T
    · rw [hx,ite_eq_left ht,indicator_of_mem ht]
      exact le_add_of_nonneg_right (hn' x)
    by_cases hv : x∈V
    · rw [hx,ite_eq_right ht,ite_eq_left hv,indicator_of_mem hv,indicator_of_notMem ht,zero_add]
    · simp [hx,ht,hv]
  have hnorm : ‖u‖^2=∫ x,‖u x‖^2 ∂volume.restrict D := by
    rw [←real_inner_self_eq_norm_sq u,L2.inner_def]
    exact integral_congr_ae (.of_forall fun x => real_inner_self_eq_norm_sq (u x))
  rw [hnorm]
  have huu : Integrable (fun x => ‖u x‖^2) (volume.restrict D) := (Lp.memLp u).integrable_norm_pow (by decide)
  calc
    _ ≤ ∫ x in D,T.indicator f x+V.indicator g x := integral_mono_ae huu ((hi.add hj).mono_measure Measure.restrict_le_self) hh
    _ ≤ ∫ x,T.indicator f x+V.indicator g x := setIntegral_le_integral (hi.add hj) (.of_forall fun x => add_nonneg (hn x) (hn' x))
    _ = _ := by rw [integral_add hi hj,integral_indicator hT.measurableSet,integral_indicator hV.measurableSet]

private theorem scalar_pair {C B D h v L Z w₁ w₂ g₁ g₂ : ℝ} (hC : 0<C) (hB : 0<B) (hD : 1≤D)
    (hh : 0<h) (hv : 0<v) (hL : 0≤L) (hZ : 0≤Z)
    (h₁ : h≤D*L) (h₂ : v≤D*L) (h₃ : L≤D*h)
    (hw₁ : w₁≤h^2*(C*Z)) (hw₂ : w₂≤v^2*(C*Z)) (hg₁ : h^2*g₁≤B*w₁) (hg₂ : v^2*g₂≤B*w₂) :
    w₁+w₂ ≤ (2*D^3*C)*h*(L*Z) ∧ h*(g₁+g₂) ≤ (2*D*B*C)*(L*Z) := by
  have hd : 0≤D := zero_le_one.trans hD
  have one (x w : ℝ) (hx : 0≤x) (hs : x≤D*L) (hw : w≤x^2*(C*Z)) : w≤D^3*C*h*(L*Z) := by
    have hxx := mul_le_mul hs (hs.trans (mul_le_mul_of_nonneg_left h₃ hd)) hx (mul_nonneg hd hL)
    exact hw.trans <| calc
      x^2*(C*Z) ≤ (D*L*(D*(D*h)))*(C*Z) := mul_le_mul_of_nonneg_right (by simpa [pow_two] using hxx) (mul_nonneg hC.le hZ)
      _ = _ := by ring
  have grad (x w g : ℝ) (hx : 0<x) (hw : w≤x^2*(C*Z)) (hg : x^2*g≤B*w) : g≤B*C*Z := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
    exact (hg.trans (mul_le_mul_of_nonneg_left hw hB.le)).trans_eq (by ring)
  constructor
  · exact (add_le_add (one h w₁ hh.le h₁ hw₁) (one v w₂ hv.le h₂ hw₂)).trans_eq (by ring)
  · have e := add_le_add (grad h w₁ g₁ hh hw₁ hg₁) (grad v w₂ g₂ hv hw₂ hg₂)
    exact (mul_le_mul_of_nonneg_left e hh.le).trans <| calc
      h*(B*C*Z+B*C*Z) ≤ (D*L)*(B*C*Z+B*C*Z) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by ring

private theorem ae_interior_mem (t : TwoDimNVBTriangle) :
    interior t.triangle.closedInterior =ᵐ[volume] t.triangle.closedInterior := by
  have hc : Convex ℝ t.triangle.closedInterior := t.triangle.convexHull_eq_closedInterior ▸ convex_convexHull _ _
  exact interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)

/-- One constant, chosen before all meshes, neighbors and FE data,
bounds both physical norms of the same Dirichlet face test whose trace
gives the lower flux-jump mass. -/
theorem exists_shape_uniform_facetFluxJump_scaling (p : {m : ℕ // 1≤m}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let edge := t.triangle.faceOpposite i
      let patch := t.triangle.closedInterior ∪ v.triangle.closedInterior
      let h := Real.sqrt (volume.real t.triangle.closedInterior)
      let ν := (μH[1]).restrict edge.closedInterior
      let jump := M.facetFluxJumpInternal p n i k u
      ∃ (P : ℝ[X]) (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
        (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P)
        (ψ : NVBPlane→ℝ), P.natDegree≤p.val-1 ∧ Continuous ψ ∧ tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
        EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior ∧
        EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior ∧
        (⇑jump =ᵐ[ν] fun y => MvPolynomial.eval (fun j => y j) left.extension) ∧
        oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ (∫ y,jump y*ψ y ∂ν) ∧
        ∀ D : Opens NVBPlane,(D=Ω ∨ D=⟨interior patch,isOpen_interior⟩) →
          ∃ (w : SpatialH10 ⟨2,by decide⟩ D) (value : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
            (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
            w.value.val=value ∧ w.gradient ⟨2,by decide⟩ D=G ∧
            (⇑value =ᵐ[volume.restrict (D : Set NVBPlane)] ψ) ∧
            (⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] gradient ψ) ∧
            ‖value‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖G‖^2 ≤ C*‖jump‖^2 := by
  let d := p.val-1
  obtain ⟨A,hA,mass⟩ := planeNVBFacetBubble_cellMass_internal d
  obtain ⟨B,hB,inv⟩ := exists_shape_uniform_polynomial_inverse (d+2) σ (zero_lt_one.trans_le hσ)
  let S := Real.sqrt σ
  have hS : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hσ
  let C := max (2*S^3*A) (2*S*B*A)
  have hS₀ : 0<S := zero_lt_one.trans_le hS
  refine ⟨C,lt_of_lt_of_le (by positivity : 0<2*S^3*A) (le_max_left ..),?_⟩
  intro Ω r a hb hshape
  let geom := fun (z : PlaneNVBNode r) => (a.nodeTriangle z).edge_area_comparison (zero_lt_one.trans_le hσ) (hshape z)
  intro M n i k u t v edge patch h ν jump
  obtain ⟨P,left,right,ψ,K,hp,hLip,_,hs,ho,hl,hr,hpieces,hDir,hjump,hpair⟩ := M.facetFluxJump_h10_internal p n i k u
  let z := M.val.leafNodes.get n
  let z' := M.val.leafNodes.get k.val.1
  let T := t.triangle.closedInterior
  let V := v.triangle.closedInterior
  let vsize := Real.sqrt (volume.real V)
  let A₀ := edge.points 0
  let B₀ := edge.points 1
  let L := dist A₀ B₀
  let Z := ∫ s in Icc (0:ℝ) 1,(P.eval s)^2
  let f := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) left.weighted
  let g := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) right.weighted
  have hf := TwoDimNVBTriangle.cellBubble_eval_smooth_internal left.weighted
  have hg := TwoDimNVBTriangle.cellBubble_eval_smooth_internal right.weighted
  have gradc {f : NVBPlane→ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) f) : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (hh.continuous_fderiv (by simp))
  have hJ : ‖jump‖^2=L*Z := left.edge_normSq_internal t i P jump hjump
  obtain ⟨ia,ib,eia,eib,_,_⟩ := left.barycentric
  obtain ⟨ja,jb,eja,ejb,_,_⟩ := right.barycentric
  have hne : A₀≠B₀ := edge.independent.injective.ne (by decide)
  have hgeom : h≤S*L ∧ L≤S*h := geom z A₀ B₀ ⟨ia,eia⟩ ⟨ib,eib⟩ hne
  have hgeom' : vsize≤S*L ∧ L≤S*vsize := geom z' A₀ B₀ ⟨ja,eja⟩ ⟨jb,ejb⟩ hne
  have eh : h^2=volume.real T := Real.sq_sqrt t.area_pos_internal.le
  have ev : vsize^2=volume.real V := Real.sq_sqrt v.area_pos_internal.le
  have hw₁ := mass P hp t i A₀ B₀ left
  have hw₂ := mass P hp v k.val.2 A₀ B₀ right
  have hgi := inv (a.nodeTriangle z) (hshape z) left.weighted (left.degree_weighted.trans (Nat.add_le_add_right hp 2))
  have hgj := inv (a.nodeTriangle z') (hshape z') right.weighted (right.degree_weighted.trans (Nat.add_le_add_right hp 2))
  let w₁ := ∫ x in T,(f x)^2
  let w₂ := ∫ x in V,(g x)^2
  let g₁ := ∫ x in T,‖gradient f x‖^2
  let g₂ := ∫ x in V,‖gradient g x‖^2
  have hw₁' : w₁≤h^2*(A*Z) := eh.symm ▸ hw₁
  have hw₂' : w₂≤vsize^2*(A*Z) := ev.symm ▸ hw₂
  have hg₁ : h^2*g₁≤B*w₁ := eh.symm ▸ hgi
  have hg₂ : vsize^2*g₂≤B*w₂ := ev.symm ▸ hgj
  have hb := scalar_pair hA hB hS (Real.sqrt_pos.mpr t.area_pos_internal) (Real.sqrt_pos.mpr v.area_pos_internal)
    (show 0≤L from dist_nonneg) (show 0≤Z from integral_nonneg (fun _ => sq_nonneg _))
    hgeom.1 hgeom'.1 hgeom.2 hw₁' hw₂' hg₁ hg₂
  refine ⟨P,left,right,ψ,hp,hLip.continuous,hs,ho,hl,hr,hjump,hpair,?_⟩
  intro D hD
  obtain ⟨w,value,G,ew,eg,eu,eG⟩ := hDir D hD
  refine ⟨w,value,G,ew,eg,eu,eG,?_,?_⟩
  · have he : ⇑value=ᵐ[volume.restrict (D : Set NVBPlane)] fun x => if x∈T then f x else if x∈V then g x else 0 := by
      apply eu.trans
      apply Filter.Eventually.of_forall
      intro x
      change ψ x=if x∈T then f x else if x∈V then g x else 0
      by_cases hx : x∈T
      · rw [ite_eq_left hx]; exact hl hx
      by_cases hy : x∈V
      · rw [ite_eq_right hx,ite_eq_left hy]; exact hr hy
      · rw [ite_eq_right hx,ite_eq_right hy]
        exact ho (fun q => q.elim hx hy)
    have hv := norm_sq_two_cells T V _ t.triangle.isCompact_closedInterior v.triangle.isCompact_closedInterior f g hf.continuous hg.continuous value he
    simp only [Real.norm_eq_abs,sq_abs] at hv
    rw [hJ]
    exact (hv.trans hb.1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _))
      (mul_nonneg dist_nonneg (integral_nonneg (fun _ => sq_nonneg _))))
  · have he : ⇑G=ᵐ[volume.restrict (D : Set NVBPlane)] fun x =>
        if x∈T then gradient f x else if x∈V then gradient g x else 0 := by
      apply eG.trans
      apply ae_restrict_of_ae
      filter_upwards [hpieces,ae_interior_mem t,ae_interior_mem v] with x hx h₁ h₂
      change gradient ψ x=if x∈interior T then gradient f x else if x∈interior V then gradient g x else 0 at hx
      change x∈interior T ↔ x∈T at h₁
      change x∈interior V ↔ x∈V at h₂
      simpa only [propext h₁,propext h₂] using hx
    have hv := norm_sq_two_cells T V _ t.triangle.isCompact_closedInterior v.triangle.isCompact_closedInterior _ _ (gradc hf) (gradc hg) G he
    rw [hJ]
    exact ((mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans hb.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg dist_nonneg (integral_nonneg (fun _ => sq_nonneg _))))

theorem PlaneNVBInitialV2.facetFluxJump_h10_scaling_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {m : ℕ // 1≤m}) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let edge := t.triangle.faceOpposite i
      let patch := t.triangle.closedInterior ∪ v.triangle.closedInterior
      let h := Real.sqrt (volume.real t.triangle.closedInterior)
      let ν := (μH[1]).restrict edge.closedInterior
      let jump := M.facetFluxJumpInternal p n i k u
      ∃ (P : ℝ[X]) (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
        (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P)
        (ψ : NVBPlane→ℝ), P.natDegree≤p.val-1 ∧ Continuous ψ ∧ tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
        EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior ∧
        EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior ∧
        (⇑jump =ᵐ[ν] fun y => MvPolynomial.eval (fun j => y j) left.extension) ∧
        oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ (∫ y,jump y*ψ y ∂ν) ∧
        ∀ D : Opens NVBPlane,(D=Ω ∨ D=⟨interior patch,isOpen_interior⟩) →
          ∃ (w : SpatialH10 ⟨2,by decide⟩ D) (value : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
            (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
            w.value.val=value ∧ w.gradient ⟨2,by decide⟩ D=G ∧
            (⇑value =ᵐ[volume.restrict (D : Set NVBPlane)] ψ) ∧
            (⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] gradient ψ) ∧
            ‖value‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖G‖^2 ≤ C*‖jump‖^2 := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_facetFluxJump_scaling p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
