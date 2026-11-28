module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBShapeBound
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientRadialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientPolynomialInternal
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Gradient inverse bound for the actual cubic-bubble test with one
constant for all descendant triangles of the tagged initial forest. -/

public section

open Set Metric MeasureTheory

namespace SpaceTimeOptimality.Optimality

theorem exists_shape_uniform_cellBubble_scaledGradient (p : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Set NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 Ω r), a.HasShapeBound σ → ∀ (z : PlaneNVBNode r) (q : MvPolynomial (Fin 2) ℝ), q.totalDegree≤p →
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      let f := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
      volume.real K * (∫ x in K, ‖gradient (fun y => t.cellBubbleInternal y * f y) x‖^2)
        ≤ C * (∫ x in K,f x^2) := by
  obtain ⟨B,hB,hrad⟩ := planeNVBCellBubble_radialDerivativeBound_internal (p+3)
  refine ⟨9*σ*B,by positivity,?_⟩
  intro Ω r a hshape
  intro z q hq t K f
  let g := fun y => t.cellBubbleInternal y * f y
  let d := diam K
  let V := volume.real K
  let c := d/(2*V)
  have hV : 0<V := t.area_pos_internal
  have hd : d^2≤σ*V := hshape z
  have hc : 0≤c := div_nonneg diam_nonneg (by positivity)
  have hscale : V*c^2≤σ := by
    rw [show V*c^2=d^2/(4*V) by dsimp [c]; field_simp [hV.ne']; ring]
    exact (div_le_iff₀ (by positivity)).mpr (hd.trans (by nlinarith [mul_nonneg (show 0≤σ by linarith) hV.le]))
  let v := t.triangle.points
  let Y i := fun x : NVBPlane => fderiv ℝ g x (x-v i)
  have hK : IsCompact K := t.triangle.isCompact_closedInterior
  have hf := TwoDimNVBTriangle.cellBubble_eval_smooth_internal q
  have hg : ContDiff ℝ 1 g := (t.cellBubble_smooth_internal.mul hf).of_le (by simp)
  have hg' (i) : Continuous (Y i) := (hg.continuous_fderiv (by simp)).clm_apply (continuous_id.sub continuous_const)
  have hin (i) : v i∈K := by
    dsimp [K,v]; rw [← t.triangle.convexHull_eq_closedInterior]; exact subset_convexHull ℝ _ (mem_range_self i)
  have hradial i := hrad t (v i) (hin i) g hg (fun x => by
    obtain ⟨P,hP,he⟩ := t.cellBubble_mul_linePolynomial_internal q (v i) x
    exact ⟨P,hP.trans (Nat.add_le_add_right hq 3),he⟩)
  have hpoint (x : NVBPlane) : ‖gradient g x‖^2 ≤ (3*c^2)*∑ i,(Y i x)^2 := by
    have hL := t.cellBubble_clm_radialNorm_internal x (fderiv ℝ g x)
    have hCS := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => ‖Y i x‖)
    simp only [Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs,sq_abs] at hCS
    rw [gradient, LinearIsometryEquiv.norm_map]
    apply (pow_le_pow_left₀ (norm_nonneg _) hL 2).trans
    change (c*(∑ i,‖Y i x‖))^2≤_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hCS (sq_nonneg c)).trans_eq (by ring)
  have hgc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (hg.continuous_fderiv (by simp))
  have hi i := ((hg' i).pow 2).continuousOn.integrableOn_compact hK (μ:=volume)
  have hsum := integral_mono (μ:=volume.restrict K) ((hgc.norm.pow 2).continuousOn.integrableOn_compact hK)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (3*c^2)) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at hsum
  have hbase : (∫ x in K,(g x)^2) ≤ ∫ x in K,(f x)^2 := by
    apply setIntegral_mono_on ((hg.continuous.pow 2).continuousOn.integrableOn_compact hK)
      ((hf.continuous.pow 2).continuousOn.integrableOn_compact hK) hK.measurableSet
    intro x hx
    have he := t.cellBubble_bounds_internal x hx
    change (t.cellBubbleInternal x*f x)^2≤f x^2
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.1 he.2 2) (sq_nonneg _)).trans_eq (by simp)
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hradial i).trans (mul_le_mul_of_nonneg_left hbase hB.le))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁
  have hnon : 0≤∫ x in K,f x^2 := integral_nonneg fun _ => sq_nonneg _
  calc
    V*(∫ x in K, ‖gradient g x‖^2) ≤ V*((3*c^2)*(3*(B*∫ x in K,f x^2))) :=
      mul_le_mul_of_nonneg_left (hsum.trans <| mul_le_mul_of_nonneg_left h₁ (by positivity)) hV.le
    _ = 9*(V*c^2)*(B*∫ x in K,f x^2) := by ring
    _ ≤ 9*σ*(B*∫ x in K,f x^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (mul_nonneg hB.le hnon)
    _ = _ := by ring

theorem planeNVBCellBubble_scaledGradient_internal {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (p : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (z : PlaneNVBNode r) (q : MvPolynomial (Fin 2) ℝ), q.totalDegree≤p →
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      let f := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
      volume.real K * (∫ x in K, ‖gradient (fun y => t.cellBubbleInternal y * f y) x‖^2)
        ≤ C * (∫ x in K,f x^2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_scaledGradient p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
