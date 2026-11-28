module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBShapeBound
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleShapeScalingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialLaplacianBridgeInternal

/-! A shape-uniform inverse estimate for the actual polynomial Laplacian
on every physical descendant triangle of a fixed planar NVB family. -/

public section

open Set MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality

/-- The classical gradient of a physical polynomial has the evaluated
formal partial derivatives as its Euclidean coordinates. -/
theorem planeNVBPolynomial_gradient_coord_internal (q : MvPolynomial (Fin 2) ℝ)
    (i : Fin 2) (x : NVBPlane) :
    (gradient (fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q) x) i =
      MvPolynomial.eval (fun j => x j) (pderiv i q) := by
  let g := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q
  let e : NVBPlane := EuclideanSpace.single i 1
  have eg : fderiv ℝ g x e = (gradient g x) i := by
    rw [←inner_gradient_left,EuclideanSpace.inner_single_right]
    simp
  have hd := ((TwoDimNVBTriangle.cellBubble_eval_smooth_internal q).differentiable
    (by simp) x).lineDeriv_eq_fderiv (v:=e)
  rw [←eg,←hd]
  change deriv (fun s : ℝ => MvPolynomial.eval (fun j => x j+s*e j) q) 0=_
  rw [planeNVBNormalPolynomial_deriv_internal]
  simp [e,planeNVBNormalPolynomialInternal,EuclideanSpace.single]

private theorem partialDegree (q : MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    (pderiv i q).totalDegree ≤ q.totalDegree := by
  apply (mem_restrictTotalDegree _ _ _).mp
  have hq : q∈restrictTotalDegree (Fin 2) ℝ q.totalDegree :=
    (mem_restrictTotalDegree _ _ _).mpr le_rfl
  intro m hm
  change m∈(pderiv i q).support at hm
  have hs : m+Finsupp.single i 1∈q.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have h := hq hs
  change (m+Finsupp.single i 1).sum (fun _ e => e) ≤ q.totalDegree at h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  exact (Nat.le_add_right _ _).trans h

/-- The area weight is the square of the planar estimator scale. The
coefficient is fixed for all descendant triangles and all degree-p fields. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_polynomialLaplacianInverse
    (p : ℕ) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r), a.HasShapeBound σ →
      ∀ (z : PlaneNVBNode r) (q : MvPolynomial (Fin 2) ℝ),
      q.totalDegree≤p →
      let K := (a.nodeTriangle z).triangle.closedInterior
      volume.real K * (∫ x in K, (MvPolynomial.eval (fun i => x i) (heatCellCoordinateLaplacianInternal 2 q))^2) ≤
        C * (∫ x in K, ‖gradient (fun y : NVBPlane => MvPolynomial.eval (fun i => y i) q) x‖^2) := by
  obtain ⟨C,hC,inv⟩ := exists_shape_uniform_polynomial_inverse p σ (zero_lt_one.trans_le hσ)
  refine ⟨2*C,by positivity,?_⟩
  intro Ω r a shape z q hq K
  let evalP (P : MvPolynomial (Fin 2) ℝ) := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) P
  let Q (i : Fin 2) := pderiv i q
  let L := heatCellCoordinateLaplacianInternal 2 q
  let V := volume.real K
  have smooth (P : MvPolynomial (Fin 2) ℝ) : ContDiff ℝ 1 (evalP P) :=
    (TwoDimNVBTriangle.cellBubble_eval_smooth_internal P).of_le (by simp)
  have gcont (P : MvPolynomial (Fin 2) ℝ) : Continuous (gradient (evalP P)) :=
    (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp ((smooth P).continuous_fderiv (by simp))
  have hK := (a.nodeTriangle z).triangle.isCompact_closedInterior
  have gi (i : Fin 2) : IntegrableOn (fun x => ‖gradient (evalP (Q i)) x‖^2) K volume :=
    ((gcont _).norm.pow 2).continuousOn.integrableOn_compact hK
  have vi (i : Fin 2) : IntegrableOn (fun x => (evalP (Q i) x)^2) K volume :=
    ((smooth _).continuous.pow 2).continuousOn.integrableOn_compact hK
  have point (x : NVBPlane) : (evalP L x)^2 ≤ 2 * ∑ i : Fin 2, ‖gradient (evalP (Q i)) x‖^2 := by
    have he : evalP L x = ∑ i,evalP (pderiv i (Q i)) x := by
      change MvPolynomial.eval (fun j => x j) (∑ i,pderiv i (Q i))=_
      rw [map_sum]
    have hi (i : Fin 2) : (evalP (pderiv i (Q i)) x)^2 ≤ ‖gradient (evalP (Q i)) x‖^2 := by
      have coord : (gradient (evalP (Q i)) x) i=evalP (pderiv i (Q i)) x :=
        planeNVBPolynomial_gradient_coord_internal (Q i) i x
      rw [←coord]
      have hc := PiLp.norm_apply_le (gradient (evalP (Q i)) x) i
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hc 2
    have hsum := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i : Fin 2 => evalP (pderiv i (Q i)) x)
    rw [he]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) (by norm_num))
  have integrated := integral_mono (μ:=volume.restrict K)
    (((smooth L).continuous.pow 2).continuousOn.integrableOn_compact hK)
    ((integrable_finsetSum _ fun i _ => gi i).const_mul 2) point
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => gi i)] at integrated
  have values : (∫ x in K, ‖gradient (evalP q) x‖^2)=∑ i, ∫ x in K, (evalP (Q i) x)^2 := by
    rw [←integral_finsetSum _ (fun i _ => vi i)]
    apply integral_congr_ae
    filter_upwards with x
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun s : ℝ => s^2) (planeNVBPolynomial_gradient_coord_internal q i x)
  have bounds := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin 2) _ =>
    inv (a.nodeTriangle z) (shape z) (Q i) ((partialDegree q i).trans hq)
  change V*(∫ x in K, (evalP L x)^2) ≤ (2*C)*(∫ x in K, ‖gradient (evalP q) x‖^2)
  calc
    _ ≤ V*(2*∑ i : Fin 2, ∫ x in K, ‖gradient (evalP (Q i)) x‖^2) :=
      mul_le_mul_of_nonneg_left integrated (a.nodeTriangle z).area_pos_internal.le
    _ = 2*∑ i : Fin 2,V*(∫ x in K, ‖gradient (evalP (Q i)) x‖^2) := by rw [←Finset.mul_sum]; ring
    _ ≤ 2*∑ i : Fin 2,C*(∫ x in K, (evalP (Q i) x)^2) := mul_le_mul_of_nonneg_left bounds (by norm_num)
    _ = _ := by rw [←Finset.mul_sum,values]; ring

/-- The area weight is the square of the planar estimator scale. The
coefficient is fixed for all descendant triangles and all degree-p fields. -/
theorem PlaneNVBInitialV2.polynomialLaplacianInverse_internal
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (p : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (z : PlaneNVBNode r) (q : MvPolynomial (Fin 2) ℝ),
      q.totalDegree≤p →
      let K := (a.nodeTriangle z).triangle.closedInterior
      volume.real K * (∫ x in K, (MvPolynomial.eval (fun i => x i) (heatCellCoordinateLaplacianInternal 2 q))^2) ≤
        C * (∫ x in K, ‖gradient (fun y : NVBPlane => MvPolynomial.eval (fun i => y i) q) x‖^2) := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_polynomialLaplacianInverse p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
