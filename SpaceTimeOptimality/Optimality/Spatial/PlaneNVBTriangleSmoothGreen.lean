module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTraceAffineVolumeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetHalfSpaceIBPInternal
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetOppositeNormalsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxIBPInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianInverseInternal

/-! Green's formula on the triangular reference cell in barycentric
coordinates. Vertical and horizontal sections are closed intervals. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The reference triangle with vertices (0,0), (1,0), (1,1). -/
def planeNVBReferenceSlopeCell : Set (ℝ×ℝ) := {x | 0≤x.2 ∧ x.2≤x.1 ∧ x.1≤1}

private theorem slope_closed : IsClosed planeNVBReferenceSlopeCell :=
  (isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))

private theorem slope_compact : IsCompact planeNVBReferenceSlopeCell := by
  apply (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)).of_isClosed_subset slope_closed
  exact fun x h => ⟨⟨h.1.trans h.2.1,h.2.2⟩,⟨h.1,h.2.1.trans h.2.2⟩⟩

private theorem slope_vertical (F : ℝ×ℝ → ℝ) (hF : Continuous F) :
    (∫ x in planeNVBReferenceSlopeCell,F x)=∫ u in Icc (0:ℝ) 1, ∫ v in Icc 0 u,F (u,v) := by
  let D := planeNVBReferenceSlopeCell
  have hi : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff slope_closed.measurableSet).mpr (hF.continuousOn.integrableOn_compact slope_compact)
  rw [←integral_indicator slope_closed.measurableSet]
  change (∫ x,D.indicator F x ∂(volume : Measure ℝ).prod volume)=_
  rw [integral_prod _ hi,←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  by_cases hu : u∈Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem hu,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro v
    have e : (u,v)∈D ↔ v∈Icc 0 u := ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hu.2⟩⟩
    by_cases h : v∈Icc 0 u <;> simp [e,h,D]
  · rw [Set.indicator_of_notMem hu]
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro v
    exact Set.indicator_of_notMem (fun h : (u,v)∈D => hu ⟨h.1.trans h.2.1,h.2.2⟩) _

private theorem slope_horizontal (F : ℝ×ℝ → ℝ) (hF : Continuous F) :
    (∫ x in planeNVBReferenceSlopeCell,F x)=∫ v in Icc (0:ℝ) 1, ∫ u in Icc v 1,F (u,v) := by
  let D := planeNVBReferenceSlopeCell
  have hi : Integrable (D.indicator F) ((volume : Measure ℝ).prod volume) :=
    (integrable_indicator_iff slope_closed.measurableSet).mpr (hF.continuousOn.integrableOn_compact slope_compact)
  rw [←integral_indicator slope_closed.measurableSet]
  change (∫ x,D.indicator F x ∂(volume : Measure ℝ).prod volume)=_
  rw [integral_prod_symm _ hi,←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  by_cases hv : v∈Icc (0:ℝ) 1
  · rw [Set.indicator_of_mem hv,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    have e : (u,v)∈D ↔ u∈Icc v 1 := ⟨fun h => h.2,fun h => ⟨hv.1,h⟩⟩
    by_cases h : u∈Icc v 1 <;> simp [e,h,D]
  · rw [Set.indicator_of_notMem hv]
    apply integral_eq_zero_of_ae
    apply Filter.Eventually.of_forall
    intro u
    exact Set.indicator_of_notMem (fun h : (u,v)∈D => hv ⟨h.1,h.2.1.trans h.2.2⟩) _

/-- Green's identity in the two coordinate directions, including all
three boundary traces of a general smooth test. -/
theorem planeNVB_referenceTriangle_green (f : ℝ×ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    ((∫ x in planeNVBReferenceSlopeCell, fderiv ℝ f x (0,1)) =
      ∫ s in Icc (0:ℝ) 1, f (s,s)-f (s,0)) ∧
    ((∫ x in planeNVBReferenceSlopeCell, fderiv ℝ f x (1,0)) =
      ∫ s in Icc (0:ℝ) 1, f (1,s)-f (s,s)) := by
  have hc e : Continuous (fun x => fderiv ℝ f x e) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  constructor
  · rw [slope_vertical _ (hc _)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hu.1]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun y => f (u,y)) ?_ (((hc (0,1)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 u)
    intro y _
    exact (hf.differentiable (by simp) (u,y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y u).prodMk (hasDerivAt_id y))
  · rw [slope_horizontal _ (hc _)]
    apply setIntegral_congr_fun measurableSet_Icc
    intro v hv
    dsimp only
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hv.2]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => f (x,v)) ?_ (((hc (1,0)).comp (continuous_id.prodMk continuous_const)).intervalIntegrable v 1)
    intro x _
    exact (hf.differentiable (by simp) (x,v)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))


private def slopeWeights (z : ℝ×ℝ) : Fin 3→ℝ := ![1-z.1,z.1-z.2,z.2]

private theorem slope_weights_sum (z : ℝ×ℝ) : ∑ i,slopeWeights z i=1 := by
  simp [slopeWeights,Fin.sum_univ_three]

/-- Barycentric chart of the ordered physical triangle. Its sloping edge
represents the side from the first vertex to the third. -/
noncomputable def TwoDimNVBTriangle.slopeChart (t : TwoDimNVBTriangle) (z : ℝ×ℝ) : NVBPlane :=
  ∑ i,slopeWeights z i • t.facetBasisInternal i

private theorem slope_coords (t : TwoDimNVBTriangle) (z : ℝ×ℝ) (i : Fin 3) :
    t.facetBasisInternal.coord i (t.slopeChart z)=slopeWeights z i := by
  unfold TwoDimNVBTriangle.slopeChart
  rw [← Finset.univ.affineCombination_eq_linear_combination _ _ (slope_weights_sum z)]
  exact t.facetBasisInternal.coord_apply_combination_of_mem (Finset.mem_univ _) (slope_weights_sum z)

private theorem slope_inj (t : TwoDimNVBTriangle) : Function.Injective t.slopeChart := by
  intro z y h
  have e i := congrArg (t.facetBasisInternal.coord i) h
  simp_rw [slope_coords] at e
  have h₀ : 1-z.1=1-y.1 := e 0
  exact Prod.ext (by linarith) (e 2)

private theorem slope_image (t : TwoDimNVBTriangle) :
    t.slopeChart '' planeNVBReferenceSlopeCell=t.triangle.closedInterior := by
  have cell x : x∈t.triangle.closedInterior ↔ ∀ i,0≤t.facetBasisInternal.coord i x := by
    rw [←t.triangle.convexHull_eq_closedInterior]
    change x∈convexHull ℝ (range t.facetBasisInternal) ↔ _
    rw [t.facetBasisInternal.convexHull_eq_nonneg_coord]
    rfl
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    apply (cell _).mpr
    intro i
    rw [slope_coords]
    fin_cases i
    · exact sub_nonneg.mpr hz.2.2
    · exact sub_nonneg.mpr hz.2.1
    · exact hz.1
  · intro hx
    let c i := t.facetBasisInternal.coord i x
    have hc i : 0≤c i := (cell x).mp hx i
    have hsum : c 0+c 1+c 2=1 := by
      simpa only [Fin.sum_univ_three,add_assoc,c] using t.facetBasisInternal.sum_coord_apply_eq_one x
    let z : ℝ×ℝ := (1-c 0,c 2)
    refine ⟨z,⟨hc 2,by change c 2≤1-c 0; linarith only [hsum,hc 1],
      by change 1-c 0≤1; linarith only [hc 0]⟩,?_⟩
    apply t.facetBasisInternal.ext_elem
    intro i
    rw [slope_coords]
    change slopeWeights z i=c i
    fin_cases i
    · change 1-(1-c 0)=c 0
      ring
    · change 1-c 0-c 2=c 1
      linarith only [hsum]
    · rfl

theorem TwoDimNVBTriangle.slopeChart_apply (t : TwoDimNVBTriangle) (z : ℝ×ℝ) :
    t.slopeChart z=t.triangle.points 0 + z.1 • (t.triangle.points 1-t.triangle.points 0)
      + z.2 • (t.triangle.points 2-t.triangle.points 1) := by
  change (∑ i,slopeWeights z i • t.triangle.points i)=_
  simp [Fin.sum_univ_three,slopeWeights,sub_smul,smul_sub]
  abel

private noncomputable def slopeEuclidean : (ℝ×ℝ) ≃ᵐ NVBPlane :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2→ℝ))

private theorem slope_euclidean_volume : MeasurePreserving slopeEuclidean volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem slope_unit_volume : (∫ _ in planeNVBReferenceSlopeCell,(1:ℝ))=1/2 := by
  rw [slope_vertical _ continuous_const]
  have line (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : (∫ _ in Icc 0 u,(1:ℝ))=u := by
    simp [Real.volume_real_Icc_of_le hu.1]
  rw [setIntegral_congr_fun measurableSet_Icc line,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one,integral_id]
  norm_num

/-- Physical integration in the barycentric chart uses twice the actual
triangle area as its Jacobian. -/
theorem TwoDimNVBTriangle.slopeChart_integral (t : TwoDimNVBTriangle) (g : NVBPlane→ℝ) :
    (∫ x in t.triangle.closedInterior,g x) = 2*volume.real t.triangle.closedInterior *
      ∫ z in planeNVBReferenceSlopeCell,g (t.slopeChart z) := by
  let E := slopeEuclidean
  let S := E '' planeNVBReferenceSlopeCell
  let A := t.triangle.points 0
  let L : NVBPlane→L[ℝ] NVBPlane :=
    (EuclideanSpace.proj 0 : NVBPlane→L[ℝ] ℝ).smulRight (t.triangle.points 1-A) +
    (EuclideanSpace.proj 1 : NVBPlane→L[ℝ] ℝ).smulRight (t.triangle.points 2-t.triangle.points 1)
  let F := fun x : NVBPlane => A+L x
  have eval (x : ℝ×ℝ) : F (E x)=t.slopeChart x := by
    rw [t.slopeChart_apply]
    change A+(_+_)=_
    rw [add_assoc]
    rfl
  have inj : InjOn F S := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [eval,eval] at h
    exact congrArg E (slope_inj t h)
  have image : F '' S=t.triangle.closedInterior := by
    change F '' (E '' planeNVBReferenceSlopeCell)=_
    rw [Set.image_image]
    change (fun z => F (E z)) '' planeNVBReferenceSlopeCell=_
    simp_rw [eval]
    exact slope_image t
  have formula (f : NVBPlane→ℝ) :
      (∫ x in t.triangle.closedInterior,f x)=|L.det| *  ∫ z in planeNVBReferenceSlopeCell,f (t.slopeChart z) := by
    have d x (_ : x∈S) : HasFDerivWithinAt F L S x := (L.hasFDerivAt.const_add A).hasFDerivWithinAt
    have eq := integral_image_eq_integral_abs_det_fderiv_smul volume (E.measurableEmbedding.measurableSet_image' slope_closed.measurableSet) d inj f
    rw [image] at eq
    simp only [smul_eq_mul,integral_const_mul] at eq
    rw [eq]
    congr 1
    exact (slope_euclidean_volume.setIntegral_image_emb E.measurableEmbedding (fun y => f (F y)) _).trans
      (setIntegral_congr_fun slope_closed.measurableSet fun z _ => congrArg f (eval z))
  have unit := formula (fun _ => (1:ℝ))
  rw [slope_unit_volume] at unit
  simp only [setIntegral_const,smul_eq_mul,mul_one] at unit
  rw [formula]
  congr 1
  linarith only [unit]


/-- Integration by parts on an arbitrary nondegenerate physical triangle
along two independent edge directions. Each boundary difference uses
its physical edge parameter from zero to one. -/
theorem TwoDimNVBTriangle.smooth_edgeDirectional_green (t : TwoDimNVBTriangle)
    (f : NVBPlane→ℝ) (hf : ContDiff ℝ 1 f) :
    let a := t.triangle.points 0
    let b := t.triangle.points 1
    let c := t.triangle.points 2
    let A := volume.real t.triangle.closedInterior
    ((∫ x in t.triangle.closedInterior,fderiv ℝ f x (c-b)) =
      2*A* ∫ s in Icc (0:ℝ) 1,f (AffineMap.lineMap a c s)-f (AffineMap.lineMap a b s)) ∧
    ((∫ x in t.triangle.closedInterior,fderiv ℝ f x (b-a)) =
      2*A* ∫ s in Icc (0:ℝ) 1,f (AffineMap.lineMap b c s)-f (AffineMap.lineMap a c s)) := by
  intro a b c A
  let L : (ℝ×ℝ)→L[ℝ] NVBPlane := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (b-a) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (c-b)
  have chart : t.slopeChart=(fun z => a+L z) := by
    funext z
    rw [t.slopeChart_apply,add_assoc]
    rfl
  have C : ContDiff ℝ 1 t.slopeChart := by rw [chart]; exact contDiff_const.add L.contDiff
  have der z : HasFDerivAt t.slopeChart L z := by rw [chart]; exact L.hasFDerivAt.const_add a
  have eq (z e : ℝ×ℝ) :
      fderiv ℝ (f ∘ t.slopeChart) z e=fderiv ℝ f (t.slopeChart z) (L e) := by
    rw [fderiv_comp z (hf.differentiable (by simp) _) (der z).differentiableAt,(der z).fderiv]
    rfl
  have zeroOne : L (0,1)=c-b := by simp [L]
  have oneZero : L (1,0)=b-a := by simp [L]
  have diag (s : ℝ) : t.slopeChart (s,s)=AffineMap.lineMap a c s := by
    rw [t.slopeChart_apply,AffineMap.lineMap_apply_module]
    change a+s • (b-a)+s • (c-b)=(1-s) • a+s • c
    simp only [smul_sub,sub_smul,one_smul]
    abel
  have bottom (s : ℝ) : t.slopeChart (s,0)=AffineMap.lineMap a b s := by
    rw [t.slopeChart_apply,AffineMap.lineMap_apply_module]
    change a+s • (b-a)+(0:ℝ) • (c-b)=(1-s) • a+s • b
    simp only [smul_sub,sub_smul,one_smul,zero_smul]
    abel
  have right (s : ℝ) : t.slopeChart (1,s)=AffineMap.lineMap b c s := by
    rw [t.slopeChart_apply,AffineMap.lineMap_apply_module]
    change a+(1:ℝ) • (b-a)+s • (c-b)=(1-s) • b+s • c
    simp only [smul_sub,sub_smul,one_smul]
    abel
  obtain ⟨vertical,horizontal⟩ := planeNVB_referenceTriangle_green (f∘t.slopeChart) (hf.comp C)
  simp only [eq,zeroOne,oneZero,Function.comp_apply,diag,bottom,right] at vertical horizontal
  constructor
  · rw [t.slopeChart_integral,vertical]
  · rw [t.slopeChart_integral,horizontal]


/-- Signed boundary integration with all three actual outward unit normals
and physical Hausdorff arclength. -/
theorem TwoDimNVBTriangle.smooth_directional_green (t : TwoDimNVBTriangle)
    (f : NVBPlane→ℝ) (hf : ContDiff ℝ 1 f) (e : NVBPlane) :
    (∫ x in t.triangle.closedInterior, fderiv ℝ f x e)=∑ i : Fin 3,inner ℝ (t.facetOutwardNormalInternal i) e *
      ∫ x,f x ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior := by
  let pt := t.triangle.points
  let L : NVBPlane→L[ℝ] ℝ := ∫ x in t.triangle.closedInterior,fderiv ℝ f x
  let I (i : Fin 3) := ∫ x,f x ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
  let R : NVBPlane→L[ℝ] ℝ := ∑ i : Fin 3,I i • innerSL ℝ (t.facetOutwardNormalInternal i)
  let E (i : Fin 3) := ∫ s in Icc (0:ℝ) 1,f (AffineMap.lineMap
    ((t.triangle.faceOpposite i).points 0) ((t.triangle.faceOpposite i).points 1) s)
  let A := volume.real t.triangle.closedInterior
  have left (v : NVBPlane) : L v=∫ x in t.triangle.closedInterior,fderiv ℝ f x v :=
    ContinuousLinearMap.integral_apply ((hf.continuous_fderiv (by simp)).continuousOn.integrableOn_compact t.triangle.isCompact_closedInterior) v
  have right (v : NVBPlane) : R v=∑ i : Fin 3,inner ℝ (t.facetOutwardNormalInternal i) v*I i := by
    simp [R,sum_apply,mul_comm]
  have area (i : Fin 3) : t.triangle.height i*I i=2*A*E i := by
    dsimp only [I,E]
    rw [(t.facet_measure_internal i).1,planeNVBEdgeMeasure_integral_internal _ _ f hf.continuous.stronglyMeasurable,
      t.triangle.faceOpposite_point_eq_point_succAbove,t.triangle.faceOpposite_point_eq_point_succAbove]
    have ha : 2*A=t.triangle.height i*dist (t.triangle.points (i.succAbove 0)) (t.triangle.points (i.succAbove 1)) := by
      change 2*(volume.real t.triangle.closedInterior)=_
      rw [t.area_eq_volume_internal,t.triangle.volume_eq_height_mul
        (Fin.succAbove_ne i 0).symm (Fin.succAbove_ne i 1).symm (Fin.succAbove_right_injective.ne (by decide : (0:Fin 2)≠1))]
      ring
    rw [ha,smul_eq_mul,mul_assoc]
    rfl
  have normal (i j k : Fin 3) : inner ℝ (t.facetOutwardNormalInternal i) (pt k-pt j) =
      -t.triangle.height i*((if i=k then (1:ℝ) else 0)-(if i=j then (1:ℝ) else 0)) := by
    let N := t.facetOutwardNormalInternal i
    let b := t.triangle.altitudeFoot i
    have vertex (l : Fin 3) : inner ℝ (pt l-b) N = -t.triangle.height i*(if i=l then 1 else 0) := by
      have h := t.facet_normal_signed_coord_internal i (t.facetBasisInternal l)
      rw [t.facetBasisInternal.coord_apply] at h
      exact h
    rw [real_inner_comm,show pt k-pt j=(pt k-b)-(pt j-b) by abel,inner_sub_left,vertex,vertex]
    ring
  have combine (j k : Fin 3) : R (pt k-pt j)=2*A*(E j-E k) := by
    rw [right]
    simp_rw [normal]
    have term (i : Fin 3) : -t.triangle.height i*((if i=k then (1:ℝ) else 0)-(if i=j then 1 else 0))*I i=
        (if i=j then 2*A*E i else 0)-(if i=k then 2*A*E i else 0) := by
      split_ifs <;> simp only [sub_self,mul_zero,zero_mul,sub_zero,zero_sub,neg_mul,neg_neg,mul_one,mul_neg_one,area]
    simp only [term,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    ring
  obtain ⟨v,h⟩ := t.smooth_edgeDirectional_green f hf
  let line (i j : Fin 3) := fun s : ℝ => f (AffineMap.lineMap (pt i) (pt j) s)
  have integ (i j : Fin 3) : IntegrableOn (line i j) (Icc (0:ℝ) 1) volume :=
    (hf.continuous.comp AffineMap.lineMap_continuous).continuousOn.integrableOn_compact isCompact_Icc
  have edge (i : Fin 3) : E i=∫ s in Icc (0:ℝ) 1,line (i.succAbove 0) (i.succAbove 1) s := by
    simp only [E,line,pt,t.triangle.faceOpposite_point_eq_point_succAbove]
    rfl
  have h12 : L (pt 2-pt 1)=R (pt 2-pt 1) := by
    rw [left,combine,v,edge,edge]
    congr 1
    exact integral_sub (integ 0 2) (integ 0 1)
  have h01 : L (pt 1-pt 0)=R (pt 1-pt 0) := by
    rw [left,combine,h,edge,edge]
    congr 1
    exact integral_sub (integ 1 2) (integ 0 2)
  have ext : L.toLinearMap=R.toLinearMap := by
    apply (t.facetBasisInternal.basisOf 0).ext
    intro j
    rw [t.facetBasisInternal.basisOf_apply]
    change L (pt j.val-pt 0)=R (pt j.val-pt 0)
    rcases j with ⟨j,hj⟩
    fin_cases j
    · exact (hj rfl).elim
    · exact h01
    · change L (pt 2-pt 0)=R (pt 2-pt 0)
      rw [show pt 2-pt 0=(pt 2-pt 1)+(pt 1-pt 0) by abel,map_add,map_add,h12,h01]
  exact (left e).symm.trans ((LinearMap.congr_fun ext e).trans (right e))


/-- Continuous scalar functions are integrable for physical arclength on a closed facet. -/
theorem TwoDimNVBTriangle.integrable_facet_of_continuous (t : TwoDimNVBTriangle) (i : Fin 3) (g : NVBPlane→ℝ) (hg : Continuous g) :
    Integrable g ((μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) := by
  let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
  let : IsFiniteMeasure μ := ⟨(t.facet_measure_internal i).2.2.2⟩
  obtain ⟨C,hC⟩ := (t.triangle.faceOpposite i).isCompact_closedInterior.exists_bound_of_continuousOn hg.continuousOn
  exact (memLp_one_iff_integrable (μ:=μ)).mp (MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_mem (μ:=μH[1]) (t.triangle.faceOpposite i).isClosed_closedInterior.measurableSet).mono hC))

/-- The radial field based at a vertex vanishes in normal component on
the incident faces, and its opposite normal component is the altitude. -/
theorem TwoDimNVBTriangle.smooth_radial_green (t : TwoDimNVBTriangle) (i : Fin 3)
    (g : NVBPlane→ℝ) (hg : ContDiff ℝ 1 g) :
    (∫ x in t.triangle.closedInterior,2*g x + fderiv ℝ g x (x-t.triangle.points i))=
      t.triangle.height i * ∫ x,g x ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior := by
  classical
  let P := t.triangle.points i
  let K := t.triangle.closedInterior
  let μ := fun j => (μH[1]).restrict (t.triangle.faceOpposite j).closedInterior
  let d (m : Fin 2) := EuclideanSpace.single m (1:ℝ)
  let v (m : Fin 2) := fun x : NVBPlane => x m - P m
  let F (m : Fin 2) := fun x => v m x * g x
  have dv m x : HasFDerivAt (v m) (EuclideanSpace.proj m : NVBPlane→L[ℝ] ℝ) x :=
    (EuclideanSpace.proj m : NVBPlane→L[ℝ] ℝ).hasFDerivAt.sub_const (P m)
  have cf m : ContDiff ℝ 1 (F m) := ((EuclideanSpace.proj m : NVBPlane→L[ℝ] ℝ).contDiff.sub contDiff_const).mul hg
  have eqd m x : fderiv ℝ (F m) x (d m) = v m x * fderiv ℝ g x (d m)+g x := by
    have h := ((dv m x).mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ (v m*g) x) (d m)=_
    rw [h]
    simp [d]
  have vec x : ∑ m,v m x • d m = x-P := by
    ext m
    fin_cases m <;> simp [d,v,EuclideanSpace.single]
  have div x : 2*g x+fderiv ℝ g x (x-P)=∑ m,fderiv ℝ (F m) x (d m) := by
    rw [←vec x,map_sum]
    simp only [map_smul,smul_eq_mul,eqd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    ring
  have flux (j : Fin 3) : (∑ m,inner ℝ (t.facetOutwardNormalInternal j) (d m)*(∫ x,F m x ∂μ j))=
      (if j=i then t.triangle.height i * ∫ x,g x ∂μ i else 0) := by
    let N := t.facetOutwardNormalInternal j
    have point (x : NVBPlane) : (∑ m,inner ℝ N (d m)*F m x)=inner ℝ N (x-P)*g x := by
      rw [←vec x,inner_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      simp [F,real_inner_smul_right]
      ring
    have offset (x : NVBPlane) (hx : x∈(t.triangle.faceOpposite j).closedInterior) :
        inner ℝ N (x-P)=if j=i then t.triangle.height i else 0 := by
      let B := t.triangle.altitudeFoot j
      have h₁ : inner ℝ (x-B) N=0 := by
        have h := t.facet_normal_signed_coord_internal j x
        rw [t.facetBasis_coord_face_internal j x hx,mul_zero] at h
        exact h
      have h₂ : inner ℝ (P-B) N= -t.triangle.height j*(if j=i then 1 else 0) := by
        have h := t.facet_normal_signed_coord_internal j (t.facetBasisInternal i)
        rw [t.facetBasisInternal.coord_apply] at h
        exact h
      rw [real_inner_comm,show x-P=(x-B)-(P-B) by abel,inner_sub_left,h₁,h₂]
      by_cases h : j=i <;> simp [h]
    have integ m : Integrable (fun x => inner ℝ N (d m)*F m x) (μ j) :=
      TwoDimNVBTriangle.integrable_facet_of_continuous t j _ (continuous_const.mul (cf m).continuous)
    simp_rw [←integral_const_mul]
    rw [←integral_finsetSum _ fun m _ => integ m]
    calc
      _ = ∫ x,(if j=i then t.triangle.height i else 0)*g x ∂μ j := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=μH[1]) (t.triangle.faceOpposite j).isClosed_closedInterior.measurableSet] with x hx
        rw [point,offset x hx]
      _ = _ := by by_cases h : j=i <;> simp [h,integral_const_mul]
  have int m : IntegrableOn (fun x => fderiv ℝ (F m) x (d m)) K volume :=
    ((cf m).continuous_fderiv (by simp)).clm_apply continuous_const |>.continuousOn.integrableOn_compact t.triangle.isCompact_closedInterior
  change (∫ x in K,2*g x + fderiv ℝ g x (x-P))=_
  simp_rw [div]
  rw [integral_finsetSum _ (fun m _ => int m)]
  have boundary m : (∫ x in K,fderiv ℝ (F m) x (d m)) =
      ∑ j : Fin 3,inner ℝ (t.facetOutwardNormalInternal j) (d m)*(∫ x,F m x ∂μ j) :=
    t.smooth_directional_green (F m) (cf m) (d m)
  rw [Finset.sum_congr rfl (fun m _ => boundary m),Finset.sum_comm]
  change (∑ j,∑ m,_) = _
  simp_rw [flux]
  simp [μ]

/-- A scaled trace inequality for an arbitrary smooth test on one side of
a physical triangle. The test is unrestricted on the other two sides. -/
theorem TwoDimNVBTriangle.smooth_trace_sq (t : TwoDimNVBTriangle) (i : Fin 3)
    (w : NVBPlane→ℝ) (hw : ContDiff ℝ 1 w) :
    t.triangle.height i * (∫ x,w x^2 ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) ≤
      ∫ x in t.triangle.closedInterior,3*w x^2+(Metric.diam t.triangle.closedInterior)^2*‖fderiv ℝ w x‖^2 := by
  let P := t.triangle.points i
  let K := t.triangle.closedInterior
  let d := Metric.diam K
  have h := t.smooth_radial_green i (fun x => w x ^ 2) (hw.pow 2)
  rw [←h]
  have fcont : Continuous (fun x => fderiv ℝ (fun x => w x^2) x (x-P)) :=
    ((hw.pow 2).continuous_fderiv (by simp)).clm_apply (continuous_id.sub continuous_const)
  have gcont := (hw.continuous_fderiv (by simp)).norm.pow 2
  apply setIntegral_mono_on ((continuous_const.mul (hw.continuous.pow 2)).add fcont |>.continuousOn.integrableOn_compact t.triangle.isCompact_closedInterior)
    ((continuous_const.mul (hw.continuous.pow 2)).add (continuous_const.mul gcont) |>.continuousOn.integrableOn_compact t.triangle.isCompact_closedInterior)
    t.triangle.isClosed_closedInterior.measurableSet
  intro x hx
  have dist : ‖x-P‖≤d := by
    rw [←dist_eq_norm]
    exact Metric.dist_le_diam_of_mem t.triangle.isCompact_closedInterior.isBounded hx (t.triangle.point_mem_closedInterior i)
  have eval := (fderiv ℝ w x).le_opNorm (x-P)
  have val : |fderiv ℝ w x (x-P)|≤d*‖fderiv ℝ w x‖ :=
    (eval.trans (mul_le_mul_of_nonneg_left dist (norm_nonneg _))).trans_eq (mul_comm ..)
  have diff : fderiv ℝ (fun x => w x^2) x (x-P)=2*w x*(fderiv ℝ w x (x-P)) := by
    rw [fderiv_fun_pow 2 (hw.differentiable (by simp) x)]
    simp
  change 2*w x^2+fderiv ℝ (fun x => w x^2) x (x-P)≤3*w x^2+d^2*‖fderiv ℝ w x‖^2
  rw [diff]
  have c := mul_le_mul_of_nonneg_left val (abs_nonneg (w x))
  rw [←abs_mul] at c
  have h₁ := (le_abs_self _).trans c
  have H := sq_nonneg (|w x|-d*‖fderiv ℝ w x‖)
  nlinarith [sq_abs (w x)]


/-- Full polynomial Green identity with an arbitrary smooth test, including
the contributions from all three sides. -/
theorem TwoDimNVBTriangle.smooth_polynomial_green (t : TwoDimNVBTriangle) (q : MvPolynomial (Fin 2) ℝ)
    (φ : NVBPlane→ℝ) (hc : ContDiff ℝ 1 φ) :
    planeNVBFacetFluxCellIntegralInternal t q φ = ∑ i : Fin 3,
      ∫ x,φ x*MvPolynomial.eval (fun j => x j) (planeNVBNormalPolynomialInternal (t.facetOutwardNormalInternal i) q)
        ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior := by
  let V (Q : MvPolynomial (Fin 2) ℝ) := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) Q
  let D (m : Fin 2) := V (MvPolynomial.pderiv m q)
  let e (m : Fin 2) := EuclideanSpace.single m (1:ℝ)
  have smooth Q : ContDiff ℝ 1 (V Q) := (TwoDimNVBTriangle.cellBubble_eval_smooth_internal Q).of_le (by simp)
  have coord (f : NVBPlane→ℝ) (x : NVBPlane) (m : Fin 2) : fderiv ℝ f x (e m)=(gradient f x) m := by
    rw [←inner_gradient_left,EuclideanSpace.inner_single_right]
    simp
  have derivativeEq (m : Fin 2) (x : NVBPlane) :
      fderiv ℝ (fun x => φ x*D m x) x (e m) =
        φ x*V (MvPolynomial.pderiv m (MvPolynomial.pderiv m q)) x + D m x*(gradient φ x) m := by
    rw [fderiv_fun_mul (hc.differentiable (by simp) x) ((smooth _).differentiable (by simp) x)]
    simp only [add_apply,smul_apply,smul_eq_mul,coord]
    rw [planeNVBPolynomial_gradient_coord_internal]
  have part m := t.smooth_directional_green (fun x => φ x*D m x) (hc.mul (smooth _)) (e m)
  simp only [derivativeEq,e,EuclideanSpace.inner_single_right,RCLike.conj_to_real,one_mul] at part
  change (∑ m,∫ x in t.triangle.closedInterior,φ x*V (MvPolynomial.pderiv m (MvPolynomial.pderiv m q)) x+
    D m x*(gradient φ x) m)=_
  simp_rw [part]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let N := t.facetOutwardNormalInternal i
  let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
  have hi m : Integrable (fun x => N m*(φ x*D m x)) μ :=
    TwoDimNVBTriangle.integrable_facet_of_continuous t i _ (continuous_const.mul (hc.continuous.mul (smooth _).continuous))
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum _ fun m _ => hi m]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [planeNVBNormalPolynomial_eval_internal,Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by change N m*(φ x*D m x)=φ x*(N m*D m x); ring


/-- Local smooth-test trace control in the estimator's area-based metric.
The same shape number applies to every side and every descendant. -/
theorem TwoDimNVBTriangle.smooth_trace_scaled (t : TwoDimNVBTriangle) (i : Fin 3)
    (σ : ℝ) (hσ : 1≤σ) (shape : (Metric.diam t.triangle.closedInterior)^2≤σ * volume.real t.triangle.closedInterior)
    (w : NVBPlane→ℝ) (hw : ContDiff ℝ 1 w) :
    let A := volume.real t.triangle.closedInterior
    let U := ∫ x in t.triangle.closedInterior,w x^2
    let V := ∫ x in t.triangle.closedInterior,‖gradient w x‖^2
    (Real.sqrt A)⁻¹*(∫ x,w x^2 ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) ≤
      (3*σ+σ^2)*(A⁻¹*U+V) := by
  intro A U V
  let K := t.triangle.closedInterior
  let d := Metric.diam K
  let h := Real.sqrt A
  let H := t.triangle.height i
  let j := i.succAbove 0
  let k := i.succAbove 1
  let l := dist (t.triangle.points j) (t.triangle.points k)
  let r := h⁻¹*H⁻¹
  have hA : 0<A := t.area_pos_internal
  have hh : 0<h := Real.sqrt_pos.mpr hA
  have hH : 0<H := t.triangle.height_pos i
  have hσ₀ : 0<σ := zero_lt_one.trans_le hσ
  have size : d≤σ*h := by
    apply (sq_le_sq₀ Metric.diam_nonneg (mul_nonneg hσ₀.le hh.le)).mp
    rw [mul_pow,show h^2=A from Real.sq_sqrt hA.le]
    exact shape.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hσ, sq_nonneg (σ-1)] : σ≤σ^2) hA.le)
  have hl : l≤d := Metric.dist_le_diam_of_mem t.triangle.isCompact_closedInterior.isBounded
    (t.triangle.point_mem_closedInterior j) (t.triangle.point_mem_closedInterior k)
  have area : A=2⁻¹*H*l := t.area_eq_volume_internal.trans (t.triangle.volume_eq_height_mul
    (Fin.succAbove_ne i 0).symm (Fin.succAbove_ne i 1).symm (Fin.succAbove_right_injective.ne (by decide : (0:Fin 2)≠1)))
  have factor : r≤σ*A⁻¹ := by
    have le := mul_le_mul_of_nonneg_left (hl.trans size) hH.le
    dsimp only [r]
    field_simp [hh.ne',hH.ne',hA.ne']
    nlinarith only [area,le,hA]
  let F := ∫ x,w x^2 ∂(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
  have pU : 0≤U := integral_nonneg fun _ => sq_nonneg _
  have pV : 0≤V := integral_nonneg fun _ => sq_nonneg _
  have ht : H*F ≤ 3*U+d^2*V := by
    have h := t.smooth_trace_sq i w hw
    have hg : Continuous (fun x => ‖fderiv ℝ w x‖^2) := (hw.continuous_fderiv (by simp)).norm.pow 2
    have intU := (hw.continuous.pow 2).continuousOn.integrableOn_compact t.triangle.isCompact_closedInterior (μ:=volume)
    have intV := hg.continuousOn.integrableOn_compact t.triangle.isCompact_closedInterior (μ:=volume)
    have sum := integral_add (intU.const_mul 3) (intV.const_mul (d^2))
    have e : (∫ x in K,3*w x^2+d^2*‖fderiv ℝ w x‖^2)=3*U+d^2*V := by
      refine sum.trans ?_
      rw [integral_const_mul,integral_const_mul]
      simp only [U,V,gradient,LinearIsometryEquiv.norm_map,Pi.pow_apply]
    exact h.trans_eq e
  have scaleGrad : (σ*A⁻¹)*d^2 ≤ σ^2 := by
    have eq : (σ*A⁻¹)*(σ*A)=σ^2 := by field_simp [hA.ne']
    exact (mul_le_mul_of_nonneg_left shape (mul_nonneg hσ₀.le (inv_nonneg.mpr hA.le))).trans_eq eq
  change h⁻¹ * F ≤ _
  calc
    _ = r*(H*F) := by dsimp [r];field_simp [hH.ne']
    _ ≤ (σ*A⁻¹)*(3*U+d^2*V) := (mul_le_mul_of_nonneg_left ht
      (mul_nonneg (inv_nonneg.mpr hh.le) (inv_nonneg.mpr hH.le))).trans
      (mul_le_mul_of_nonneg_right factor (by positivity))
    _ ≤ _ := by
      have e := mul_le_mul_of_nonneg_right scaleGrad pV
      have p := mul_nonneg (sq_nonneg σ) (mul_nonneg (inv_nonneg.mpr hA.le) pU)
      have p' := mul_nonneg hσ₀.le pV
      linarith only [e,p,p']

end SpaceTimeOptimality.Optimality
