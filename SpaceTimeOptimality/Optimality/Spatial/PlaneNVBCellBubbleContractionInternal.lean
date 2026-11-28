module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGeometryInternal
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Change of variables for contractions into a planar triangle and
the corresponding lower mass bound for its physical barycentric bubble. -/

public section

open Set Affine MeasureTheory
open scoped Pointwise

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

private theorem integral_lineMap (K : Set NVBPlane) (c : NVBPlane) (s : ℝ) (hs : 0<s)
    (f : NVBPlane → ℝ) :
    (∫ x in K,f (AffineMap.lineMap c x s))=(s^2)⁻¹*∫ y in (fun x => AffineMap.lineMap c x s) '' K,f y := by
  let d := (1-s) • c
  let L := fun x : NVBPlane => d+s • x
  have hL (x : NVBPlane) : AffineMap.lineMap c x s=L x := AffineMap.lineMap_apply_module c x s
  have him : L '' K=(d+·) '' (s • K) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨s • z,⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z,hz,rfl⟩
  simp_rw [hL]
  rw [him]
  have tr := (measurePreserving_add_left (volume : Measure NVBPlane) d).setIntegral_image_emb
    (measurableEmbedding_addLeft d) f (s • K)
  rw [tr]
  simpa only [L,NVBPlane,finrank_euclideanSpace_fin,smul_eq_mul] using
    Measure.setIntegral_comp_smul_of_pos (volume : Measure NVBPlane) (fun y => f (d+y)) K hs

theorem cellBubble_contracted_mass_internal (t : TwoDimNVBTriangle) (s : ℝ) (hs : 0<s) (hhalf : s≤1/2)
    (f : NVBPlane → ℝ) (hf : Continuous f) :
    (∫ x in t.triangle.closedInterior,f (AffineMap.lineMap t.triangle.centroid x s)^2)≤
      ((s^2)⁻¹*216)*∫ x in t.triangle.closedInterior,t.cellBubbleInternal x*f x^2 := by
  let K := t.triangle.closedInterior
  let L := fun x : NVBPlane => AffineMap.lineMap t.triangle.centroid x s
  let D := L '' K
  let F := fun x => t.cellBubbleInternal x*f x^2
  have hK : IsCompact K := t.triangle.isCompact_closedInterior
  have hL : Continuous L := by
    change Continuous (fun x : NVBPlane => AffineMap.lineMap t.triangle.centroid x s)
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  have hD : IsCompact D := hK.image hL
  have hsub : D⊆K := by
    rintro y ⟨x,hx,rfl⟩
    exact (t.cellBubble_centroidContraction_internal x hx s hs.le hhalf).1
  have hF : Continuous F := t.cellBubble_continuous_internal.mul (hf.pow 2)
  have hmono : (∫ y in D,f y^2)≤∫ y in D,216*F y := by
    apply setIntegral_mono_on ((hf.pow 2).continuousOn.integrableOn_compact hD)
      ((continuous_const.mul hF).continuousOn.integrableOn_compact hD) hD.measurableSet
    rintro y ⟨x,hx,rfl⟩
    have h := (t.cellBubble_centroidContraction_internal x hx s hs.le hhalf).2
    change f (L x)^2≤216*(t.cellBubbleInternal (L x)*f (L x)^2)
    have h' : 1≤216*t.cellBubbleInternal (L x) := by change (1:ℝ)/216≤t.cellBubbleInternal (L x) at h; linarith
    exact (by ring : f (L x)^2=1*f (L x)^2).le.trans
      ((mul_le_mul_of_nonneg_right h' (sq_nonneg _)).trans_eq (mul_assoc _ _ _))
  have hpos : 0≤ᵐ[volume.restrict K] F := by
    filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx
    exact mul_nonneg (t.cellBubble_bounds_internal x hx).1 (sq_nonneg _)
  have hint : (∫ x in D,F x)≤∫ x in K,F x := setIntegral_mono_set
    (hF.continuousOn.integrableOn_compact hK) hpos (Filter.Eventually.of_forall hsub)
  rw [integral_const_mul] at hmono
  rw [integral_lineMap K t.triangle.centroid s hs (fun x => f x^2)]
  exact (mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left hint (by norm_num))) (by positivity)).trans_eq
    (mul_assoc _ _ _).symm

/-- Exact planar Jacobian for a contraction about any physical center. -/
theorem cellBubble_integral_lineMap_internal (K : Set NVBPlane) (c : NVBPlane) (s : ℝ) (hs : 0<s)
    (f : NVBPlane → ℝ) :
    (∫ x in K,f (AffineMap.lineMap c x s))=(s^2)⁻¹*∫ y in (fun x => AffineMap.lineMap c x s) '' K,f y :=
  integral_lineMap K c s hs f

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
