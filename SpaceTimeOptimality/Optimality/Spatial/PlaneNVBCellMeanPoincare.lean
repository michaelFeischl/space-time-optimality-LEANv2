module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleContractionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Dimension-specific cell mean Poincaré estimates obtained by integrating
along segments from each vertex pair's midpoint. -/

public section

open Set Metric MeasureTheory
open scoped Topology

namespace SpaceTimeOptimality.Optimality

private theorem avg_sq {K : Set NVBPlane} (compact : IsCompact K) (positive : 0<volume.real K)
    {f : NVBPlane → ℝ} (cf : Continuous f) :
    (⨍ x in K,f x)^2 ≤ (volume.real K)⁻¹ * ∫ x in K,(f x)^2 := by
  have j := (show Even (2:ℕ) by decide).convexOn_pow.map_set_average_le
    (μ:=volume) (t:=K) (f:=f) (continuousOn_pow 2) isClosed_univ
    (ENNReal.toReal_pos_iff.mp positive).1.ne' (ENNReal.toReal_pos_iff.mp positive).2.ne
    (ae_of_all _ fun _ => mem_univ _) (cf.continuousOn.integrableOn_compact compact)
    ((cf.pow 2).continuousOn.integrableOn_compact compact)
  simpa only [setAverage_eq,smul_eq_mul] using j

private theorem unit_sq (f : ℝ → ℝ) (cf : Continuous f) :
    (∫ s in (0:ℝ)..1,f s)^2 ≤ ∫ s in (0:ℝ)..1,(f s)^2 := by
  have j := (show Even (2:ℕ) by decide).convexOn_pow.map_set_average_le
    (μ:=volume) (t:=Icc (0:ℝ) 1) (f:=f) (continuousOn_pow 2) isClosed_univ
    (by simp) isCompact_Icc.measure_lt_top.ne (ae_of_all _ fun _ => mem_univ _)
    (cf.continuousOn.integrableOn_compact isCompact_Icc) ((cf.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
  simpa [setAverage_eq,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] using j

private noncomputable def halfParameter (s : ℝ) := (1+s)/2

private noncomputable def halfCurve (y x : NVBPlane) (s : ℝ) := AffineMap.lineMap y x (halfParameter s)

private theorem halfCurve_continuous (y : NVBPlane) : Continuous (Function.uncurry (halfCurve y)) := by
  exact continuous_const.lineMap continuous_fst ((continuous_const.add continuous_snd).div_const 2)

private theorem half_segment_point (B : TwoDimNVBTriangle) (f : NVBPlane → ℝ) (cf : ContDiff ℝ 1 f)
    (y x : NVBPlane) (hy : y∈B.triangle.closedInterior) (hx : x∈B.triangle.closedInterior) :
    (f x-f (midpoint ℝ y x))^2 ≤ (diam B.triangle.closedInterior / 2)^2 *
      ∫ s in Icc (0:ℝ) 1, ‖fderiv ℝ f (halfCurve y x s)‖^2 := by
  let d := diam B.triangle.closedInterior
  let curve := halfCurve y
  have timeCont : Continuous halfParameter :=
    (show Continuous (fun s : ℝ => (1:ℝ)+s) from continuous_const.add continuous_id).div_const 2
  have pc (z : NVBPlane) : Continuous (curve z) :=
    (AffineMap.lineMap_continuous (R:=ℝ) (p:=y) (q:=z)).comp timeCont
  have hK := B.triangle.isCompact_closedInterior
  have cG : Continuous (fun z => ‖fderiv ℝ f z‖^2) := (cf.continuous_fderiv (by simp)).norm.pow 2
  let m := midpoint ℝ y x
  let D (s : ℝ) := fderiv ℝ f (curve x s) (x-m)
  have eqcurve (s : ℝ) : curve x s=AffineMap.lineMap m x s := by
    change AffineMap.lineMap y x ((1+s)/2) = AffineMap.lineMap (AffineMap.lineMap y x (⅟(2:ℝ))) x s
    rw [AffineMap.lineMap_lineMap_left]
    congr 1
    norm_num
    ring
  have dc : Continuous D := ((cf.continuous_fderiv (by simp)).comp (pc x)).clm_apply continuous_const
  have hs (s : ℝ) : HasDerivAt (fun t : ℝ => f (AffineMap.lineMap m x t)) (D s) s := by
    dsimp only [D]
    rw [eqcurve]
    exact (cf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s AffineMap.hasDerivAt_lineMap
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (f:=fun s => f (AffineMap.lineMap m x s)) (fun s _ => hs s) (dc.intervalIntegrable 0 1)
  simp only [AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] at ftc
  rw [←ftc]
  apply (unit_sq D dc).trans
  rw [intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,←integral_const_mul]
  apply setIntegral_mono_on ((dc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    ((continuous_const.mul (cG.comp (pc x))).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro s _
  have dx : ‖x-m‖≤d/2 := by
    change ‖x-midpoint ℝ y x‖≤d/2
    rw [←dist_eq_norm,dist_right_midpoint,Real.norm_two]
    have le := dist_le_diam_of_mem hK.isBounded hy hx
    linarith only [le]
  have h := ((fderiv ℝ f (curve x s)).le_opNorm (x-m)).trans
    (mul_le_mul_of_nonneg_left dx (norm_nonneg _))
  change (D s)^2 ≤ (d/2)^2 * ‖fderiv ℝ f (curve x s)‖^2
  rw [←sq_abs,←mul_pow,mul_comm (d/2)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem half_segment_contraction (B : TwoDimNVBTriangle) (G : NVBPlane→ℝ)
    (cG : Continuous G) (pos : ∀ x,0≤G x) (y : NVBPlane) (hy : y∈B.triangle.closedInterior)
    (s : ℝ) (hs : s∈Icc 0 1) :
    (∫ x in B.triangle.closedInterior,G (halfCurve y x s)) ≤ 4*∫ x in B.triangle.closedInterior,G x := by
  let K := B.triangle.closedInterior
  have hK := B.triangle.isCompact_closedInterior
  have cv : Convex ℝ K := by
    change Convex ℝ B.triangle.closedInterior
    rw [←B.triangle.convexHull_eq_closedInterior]
    exact convex_convexHull ..
  let t := halfParameter s
  have ht : 1/2≤t ∧ t≤1 := by dsimp [t,halfParameter]; constructor <;> linarith [hs.1,hs.2]
  have hp : 0<t := by linarith [ht.1]
  let L := fun x : NVBPlane => AffineMap.lineMap y x t
  let I := L '' K
  have sub : I ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact cv.lineMap_mem hy hx ⟨hp.le,ht.2⟩
  have small : (∫ x in I,G x) ≤ ∫ x in K,G x :=
    setIntegral_mono_set (cG.continuousOn.integrableOn_compact hK)
      (ae_of_all _ pos) (Filter.Eventually.of_forall sub)
  have inv : (t^2)⁻¹≤4 := (inv_le_iff_one_le_mul₀ (sq_pos_of_pos hp)).mpr (by nlinarith only [sq_nonneg (t-1/2),ht.1])
  change (∫ x in K,G (AffineMap.lineMap y x t))≤_
  rw [TwoDimNVBTriangle.cellBubble_integral_lineMap_internal K y t hp G]
  exact mul_le_mul inv small (integral_nonneg pos) (by norm_num)

private theorem half_segment (B : TwoDimNVBTriangle) (f : NVBPlane → ℝ) (cf : ContDiff ℝ 1 f)
    (y : NVBPlane) (hy : y ∈ B.triangle.closedInterior) :
    let K := B.triangle.closedInterior
    (∫ x in K,(f x-f (midpoint ℝ y x))^2) ≤ (diam K)^2 * ∫ x in K,‖fderiv ℝ f x‖^2 := by
  intro K
  let d := diam K
  let μ := volume.restrict K
  let ν := volume.restrict (Icc (0:ℝ) 1)
  let curve := halfCurve y
  let G (x : NVBPlane) := ‖fderiv ℝ f x‖^2
  let H (x : NVBPlane) (s : ℝ) := G (curve x s)
  have cG : Continuous G := (cf.continuous_fderiv (by simp)).norm.pow 2
  have hK : IsCompact K := B.triangle.isCompact_closedInterior
  have ccurve := halfCurve_continuous y
  have cH : Continuous (Function.uncurry H) := cG.comp ccurve
  have intH : Integrable (Function.uncurry H) (μ.prod ν) := by
    change Integrable _ ((volume.restrict K).prod (volume.restrict (Icc (0:ℝ) 1)))
    rw [Measure.prod_restrict]
    exact cH.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  have cm : Continuous (fun x : NVBPlane => midpoint ℝ y x) :=
    continuous_const.lineMap continuous_id continuous_const
  have bound := setIntegral_mono_on (((cf.continuous.sub (cf.continuous.comp cm)).pow 2).continuousOn.integrableOn_compact hK)
    (intH.integral_prod_left.const_mul ((d/2)^2)) hK.measurableSet (fun x hx => half_segment_point B f cf y x hy hx)
  apply bound.trans
  rw [integral_const_mul]
  change (d/2)^2 * (∫ x,∫ s,H x s ∂ν ∂μ) ≤ _
  rw [integral_integral_swap intH]
  have total := setIntegral_mono_on intH.integral_prod_right (integrableOn_const (μ:=volume) (C:=4*∫ x,G x ∂μ) isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (half_segment_contraction B G cG (fun _ => sq_nonneg _) y hy)
  rw [setIntegral_const] at total
  norm_num [Real.volume_real_Icc] at total
  refine (mul_le_mul_of_nonneg_left total (sq_nonneg (d/2))).trans_eq ?_
  change (d/2)^2 * (4 * ∫ x,G x ∂μ)=d^2 * ∫ x,G x ∂μ
  ring


/-- The squared L² deviation from the cell mean is bounded by four squared
diameters times the volume gradient energy. The constant is uniform over
all nondegenerate planar triangles. -/
theorem TwoDimNVBTriangle.smooth_mean_poincare (B : TwoDimNVBTriangle) (f : NVBPlane → ℝ)
    (cf : ContDiff ℝ 1 f) :
    let K := B.triangle.closedInterior
    (∫ x in K,(f x - ⨍ y in K,f y)^2) ≤ 4 * (diam K)^2 * ∫ x in K,‖fderiv ℝ f x‖^2 := by
  intro K
  let μ := volume.restrict K
  let A := volume.real K
  let d := diam K
  let G := ∫ x in K,‖fderiv ℝ f x‖^2
  let D (x y : NVBPlane) := (f x-f y)^2
  let E (x y : NVBPlane) := (f x-f (midpoint ℝ y x))^2
  have hK : IsCompact K := B.triangle.isCompact_closedInterior
  have hA : 0<A := B.area_pos_internal
  have product (h : NVBPlane → NVBPlane → ℝ) (cont : Continuous (Function.uncurry h)) :
      Integrable (Function.uncurry h) (μ.prod μ) := by
    change Integrable _ ((volume.restrict K).prod (volume.restrict K))
    rw [Measure.prod_restrict]
    exact cont.continuousOn.integrableOn_compact (hK.prod hK)
  have cD : Continuous (Function.uncurry D) := ((cf.continuous.comp continuous_fst).sub (cf.continuous.comp continuous_snd)).pow 2
  have cMid : Continuous (fun t : NVBPlane×NVBPlane => midpoint ℝ t.2 t.1) :=
    continuous_snd.lineMap continuous_fst continuous_const
  have cE : Continuous (Function.uncurry E) := ((cf.continuous.comp continuous_fst).sub
    (cf.continuous.comp cMid)).pow 2
  have iD := product D cD
  have iE := product E cE
  have he (x : NVBPlane) : f x - (⨍ y in K,f y) = ⨍ y in K,f x-f y := by
    rw [setAverage_eq,setAverage_eq,integral_sub (integrableOn_const (C:=f x) hK.measure_lt_top.ne)
      (cf.continuous.continuousOn.integrableOn_compact hK),setIntegral_const,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    change f x - A⁻¹*_ = A⁻¹*(A*f x-_)
    field_simp
  have small (x : NVBPlane) : (f x-(⨍ y in K,f y))^2 ≤ A⁻¹*∫ y,D x y ∂μ := by
    rw [he]
    exact avg_sq hK hA (continuous_const.sub cf.continuous)
  have centered := integral_mono (((cf.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact hK)
    (iD.integral_prod_left.const_mul A⁻¹) small
  have comparison (x y : NVBPlane) : D x y ≤ 2*(E x y+E y x) := by
    dsimp [D,E]
    rw [midpoint_comm (R:=ℝ) x y]
    nlinarith [sq_nonneg ((f x - f (midpoint ℝ y x))+(f y - f (midpoint ℝ y x)))]
  have Ei := iE.swap
  have pairbound := integral_mono iD ((iE.add Ei).const_mul 2) (fun t : NVBPlane×NVBPlane => comparison t.1 t.2)
  have compE : (∫ t : NVBPlane×NVBPlane, E t.2 t.1 ∂μ.prod μ) = ∫ t,E t.1 t.2 ∂μ.prod μ :=
    integral_prod_swap (μ:=μ) (ν:=μ) (Function.uncurry E)
  rw [integral_const_mul] at pairbound
  simp only [Pi.add_apply] at pairbound
  rw [integral_add iE Ei] at pairbound
  change (∫ t,D t.1 t.2 ∂μ.prod μ)≤2*((∫ t,E t.1 t.2 ∂μ.prod μ)+(∫ t,E t.2 t.1 ∂μ.prod μ)) at pairbound
  rw [compE] at pairbound
  have Ebound := setIntegral_mono_on iE.integral_prod_right (integrableOn_const (C:=d^2*G) hK.measure_lt_top.ne)
    hK.measurableSet (fun y hy => half_segment B f cf y hy)
  change (∫ y,∫ x,Function.uncurry E (x,y) ∂μ ∂μ)≤∫ y in K,d^2*G at Ebound
  rw [←integral_prod_symm _ iE,setIntegral_const,smul_eq_mul] at Ebound
  apply centered.trans
  rw [integral_const_mul,← integral_prod _ iD]
  have comb := pairbound.trans (mul_le_mul_of_nonneg_left (add_le_add Ebound Ebound) (by norm_num))
  apply (mul_le_mul_of_nonneg_left comb (inv_nonneg.mpr hA.le)).trans_eq
  change A⁻¹*(2*(A*(d^2*G)+A*(d^2*G))) = _
  field_simp [hA.ne']
  ring

end SpaceTimeOptimality.Optimality
