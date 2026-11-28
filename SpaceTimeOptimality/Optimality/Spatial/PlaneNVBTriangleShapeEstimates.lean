module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientEnergyInternal

/-! Physical edge-length and polynomial inverse estimates with an explicit
planar triangle shape parameter. -/

public section

open Set Metric MeasureTheory EuclideanGeometry

namespace SpaceTimeOptimality.Optimality

/-- Each edge length controls the square root of its triangle's area with
a constant fixed by the supplied diameter-squared/area bound. -/
theorem TwoDimNVBTriangle.edge_area_comparison (t : TwoDimNVBTriangle)
    {σ : ℝ} (hs : 0 < σ) (shape : diam t.triangle.closedInterior ^ 2 ≤ σ * volume.real t.triangle.closedInterior)
    (A B : NVBPlane) (hA : A ∈ range t.triangle.points) (hB : B ∈ range t.triangle.points) (hAB : A ≠ B) :
    let h := Real.sqrt (volume.real t.triangle.closedInterior)
    h ≤ Real.sqrt σ * dist A B ∧ dist A B ≤ Real.sqrt σ * h := by
  intro h
  have hσ₀ := hs.le
  obtain ⟨i,rfl⟩ := hA
  obtain ⟨j,rfl⟩ := hB
  have hij : i≠j := fun e => hAB (congrArg t.triangle.points e)
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3,i≠k ∧ j≠k := by fin_cases i <;> fin_cases j <;> decide
  let V := volume.real t.triangle.closedInterior
  let d := diam t.triangle.closedInterior
  let len := dist (t.triangle.points i) (t.triangle.points j)
  let len' := dist (t.triangle.points j) (t.triangle.points k)
  have hv (i j : Fin 3) : dist (t.triangle.points i) (t.triangle.points j)≤d :=
    dist_le_diam_of_mem t.triangle.isCompact_closedInterior.isBounded
      (t.triangle.point_mem_closedInterior i) (t.triangle.point_mem_closedInterior j)
  have hd : d≤Real.sqrt σ*h := by
    have hh := Real.sqrt_le_sqrt shape
    rw [Real.sqrt_sq diam_nonneg,Real.sqrt_mul hσ₀] at hh
    exact hh
  have hh : 0<h := Real.sqrt_pos.mpr t.area_pos_internal
  have eqv : h^2=V := Real.sq_sqrt t.area_pos_internal.le
  have hbase : V≤len*d := by
    have h₁ := t.triangle.volume_eq_mul_sin hij hik hjk
    rw [←t.area_eq_volume_internal] at h₁
    let ang := angle (t.triangle.points i) (t.triangle.points j) (t.triangle.points k)
    change V=2⁻¹*len*len'*Real.sin ang at h₁
    have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one ang) (mul_nonneg (show 0≤len from dist_nonneg) (show 0≤len' from dist_nonneg))
    have h₂ := mul_le_mul_of_nonneg_left (hv j k) (show 0≤len from dist_nonneg)
    nlinarith only [h₁,hs,h₂,mul_nonneg (show 0≤len from dist_nonneg) (show 0≤d from diam_nonneg)]
  constructor
  · apply (le_of_mul_le_mul_right _ hh)
    calc
      h*h=V := by simpa [pow_two] using eqv
      _ ≤ len*d := hbase
      _ ≤ len*(Real.sqrt σ*h) := mul_le_mul_of_nonneg_left hd dist_nonneg
      _ = _ := by ring
  · exact (hv i j).trans hd

/-- The physical polynomial inverse estimate on all shape-regular planar
triangles, uniformly in the mesh and domain. -/
theorem exists_shape_uniform_polynomial_inverse (p : ℕ) (σ : ℝ) (hs : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : TwoDimNVBTriangle),
      diam t.triangle.closedInterior ^ 2 ≤ σ * volume.real t.triangle.closedInterior →
      ∀ (q : MvPolynomial (Fin 2) ℝ), q.totalDegree ≤ p →
        let K := t.triangle.closedInterior
        let g := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
        volume.real K * (∫ x in K, ‖gradient g x‖ ^ 2) ≤ C * (∫ x in K, (g x) ^ 2) := by
  obtain ⟨B,hB,hrad⟩ := planeNVBCellBubble_radialDerivativeBound_internal p
  refine ⟨9*σ*B,by positivity,?_⟩
  intro t shape q hq K g
  let V := volume.real K
  let c := diam K/(2*V)
  have hV : 0<V := t.area_pos_internal
  have hc : 0≤c := div_nonneg diam_nonneg (by positivity)
  have hscale : V*c^2≤σ := by
    rw [show V*c^2=(diam K)^2/(4*V) by dsimp [c]; field_simp [hV.ne']; ring]
    exact (div_le_iff₀ (by positivity)).mpr (shape.trans (by nlinarith [mul_nonneg hs.le hV.le]))
  let v := t.triangle.points
  let Y i := fun x : NVBPlane => fderiv ℝ g x (x-v i)
  have hg : ContDiff ℝ 1 g := (TwoDimNVBTriangle.cellBubble_eval_smooth_internal q).of_le (by simp)
  have hgc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (hg.continuous_fderiv (by simp))
  have hK := t.triangle.isCompact_closedInterior
  have hi i : IntegrableOn (fun x => (Y i x)^2) K volume :=
    (((hg.continuous_fderiv (by simp)).clm_apply (continuous_id.sub continuous_const)).pow 2).continuousOn.integrableOn_compact hK
  have hradial i := hrad t (v i) (t.triangle.point_mem_closedInterior i) g hg (fun x => by
    obtain ⟨P,hP,he⟩ := planeNVBCellBubble_exists_linePolynomial_internal (v i) x q
    exact ⟨P,hP.trans hq,he⟩)
  have hpoint (x : NVBPlane) : ‖gradient g x‖^2≤(3*c^2)*∑ i,(Y i x)^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (t.cellBubble_clm_radialNorm_internal x (fderiv ℝ g x)) 2
    have hsum := sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => ‖Y i x‖)
    simp only [Finset.card_univ,Fintype.card_fin,Real.norm_eq_abs,sq_abs] at hsum
    rw [gradient,LinearIsometryEquiv.norm_map]
    apply h.trans
    change (c*∑ i,‖Y i x‖)^2≤_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg c)).trans_eq (by ring)
  have hint := integral_mono (μ:=volume.restrict K) ((hgc.norm.pow 2).continuousOn.integrableOn_compact hK)
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul (3*c^2)) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at hint
  have hsum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hradial i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hnon : 0≤∫ x in K,g x^2 := integral_nonneg fun _ => sq_nonneg _
  calc
    V*(∫ x in K,‖gradient g x‖^2) ≤ V*((3*c^2)*(3*(B*∫ x in K,g x^2))) :=
      mul_le_mul_of_nonneg_left (hint.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) hV.le
    _ = 9*(V*c^2)*(B*∫ x in K,g x^2) := by ring
    _ ≤ 9*σ*(B*∫ x in K,g x^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (mul_nonneg hB.le hnon)
    _ = _ := by ring

end SpaceTimeOptimality.Optimality
