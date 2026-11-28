module
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTracePullbackInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleShapeScalingInternal
@[expose] public section
open Set MeasureTheory
namespace SpaceTimeOptimality.Optimality

/-- The exact scalar transport of a physical facet trace bound from one
triangle to another, after the volume and edge Jacobians are identified. -/
private theorem trace_transport_scalar
    {A B J hs ht ls lt Ts Tt Is It C D : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hhs : hs^2=A) (hht : ht^2=B)
    (hhsp : 0<hs) (hhtp : 0<ht)
    (hls : 0<ls) (hTs : 0≤Ts) (hIs : 0≤Is)
    (hC : 0≤C) (hD : 0≤D)
    (hArea : B=J*A)
    (hFace : ls*Tt=lt*Ts)
    (hInt : It=J*Is)
    (hFixed : hs*Ts≤C*Is)
    (hLt : lt≤D*ht) (hHs : hs≤D*ls) :
    ht*Tt≤(C*D^2)*It := by
  have hJ : 0≤J := by
    by_contra hn
    have hn' : J<0 := lt_of_not_ge hn
    have : J*A<0 := mul_neg_of_neg_of_pos hn' hA
    linarith
  have hsq : ht^2=J*hs^2 := by rw [hht,hhs,hArea]
  apply le_of_mul_le_mul_left (a := ls) (by
    calc
      ls*(ht*Tt) = (lt*Ts)*ht := by rw [←hFace]; ring
      _ ≤ (D*ht*Ts)*ht := by
        have := mul_le_mul_of_nonneg_right hLt (mul_nonneg hTs hhtp.le)
        nlinarith [this]
      _ = D*(ht^2)*Ts := by ring
      _ = D*(J*hs^2)*Ts := by rw [hsq]
      _ = (D*J)*(hs*(hs*Ts)) := by ring
      _ ≤ (D*J)*(hs*(C*Is)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hFixed hhsp.le)
          (mul_nonneg hD hJ)
      _ ≤ (D*J)*((D*ls)*(C*Is)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hHs (mul_nonneg hC hIs))
          (mul_nonneg hD hJ)
      _ = ls*((C*D^2)*It) := by rw [hInt]; ring) hls

/-- Transport one fixed-reference polynomial trace estimate to another
physical triangle by the proved affine Jacobians and edge arclength. -/
private theorem trace_transport_triangle
    (s t : TwoDimNVBTriangle) (p : ℕ) (i : Fin 3)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hfixed : ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree≤p →
      Real.sqrt (volume.real s.triangle.closedInterior) *
        ‖planeNVBFacetPolynomialTraceInternal s i q‖^2 ≤
        C * ∫ x in s.triangle.closedInterior,
          (MvPolynomial.eval (fun j => x j) q)^2)
    (hLt : dist ((t.triangle.faceOpposite i).points 0)
        ((t.triangle.faceOpposite i).points 1) ≤
      D*Real.sqrt (volume.real t.triangle.closedInterior))
    (hHs : Real.sqrt (volume.real s.triangle.closedInterior) ≤
      D*dist ((s.triangle.faceOpposite i).points 0)
        ((s.triangle.faceOpposite i).points 1))
    (q : MvPolynomial (Fin 2) ℝ) (hq : q.totalDegree≤p) :
    Real.sqrt (volume.real t.triangle.closedInterior) *
        ‖planeNVBFacetPolynomialTraceInternal t i q‖^2 ≤
      (C*D^2) * ∫ x in t.triangle.closedInterior,
        (MvPolynomial.eval (fun j => x j) q)^2 := by
  let F := s.vertexAffineEquivInternal t
  let Q := planeNVBPolynomial_affinePullbackInternal F q
  let es := s.triangle.faceOpposite i
  let et := t.triangle.faceOpposite i
  let hs := Real.sqrt (volume.real s.triangle.closedInterior)
  let ht := Real.sqrt (volume.real t.triangle.closedInterior)
  let ls := dist (es.points 0) (es.points 1)
  let lt := dist (et.points 0) (et.points 1)
  let Ts := ‖planeNVBFacetPolynomialTraceInternal s i Q‖^2
  let Tt := ‖planeNVBFacetPolynomialTraceInternal t i q‖^2
  let Is := ∫ x in s.triangle.closedInterior,
    (MvPolynomial.eval (fun j => x j) Q)^2
  let It := ∫ x in t.triangle.closedInterior,
    (MvPolynomial.eval (fun j => x j) q)^2
  let A := volume.real s.triangle.closedInterior
  let B := volume.real t.triangle.closedInterior
  let J := |F.linear.toContinuousLinearEquiv.toContinuousLinearMap.det|
  have hface : ls*Tt=lt*Ts := s.vertexAffine_facetTrace_internal t i q
  have harea : B=J*A := s.vertexAffine_area_internal t
  have hint : It=J*Is := s.vertexAffine_polynomialVolume_internal t q
  have hqQ : Q.totalDegree≤p :=
    (planeNVBPolynomial_affinePullback_degree_internal F q).trans hq
  have hfix : hs*Ts≤C*Is := hfixed Q hqQ
  have hpos : 0<ls := by
    apply dist_pos.mpr
    intro he
    have he' : (0:Fin 2)=1 := es.independent.injective he
    exact (by decide : (0:Fin 2)≠1) he'
  have hIs : 0≤Is := integral_nonneg (fun x => sq_nonneg _)
  exact trace_transport_scalar s.area_pos_internal t.area_pos_internal
    (Real.sq_sqrt s.area_pos_internal.le)
    (Real.sq_sqrt t.area_pos_internal.le)
    (Real.sqrt_pos.mpr s.area_pos_internal)
    (Real.sqrt_pos.mpr t.area_pos_internal)
    hpos (sq_nonneg _) hIs hC hD harea hface hint hfix hLt hHs

/-- One shape- and degree-dependent constant bounds the actual
Hausdorff-one facet polynomial trace on every physical NVB descendant.
It is chosen before the descendant, its facet, and the polynomial. -/
theorem PlaneNVBInitialV2.exists_uniformPolynomialFacetTrace_internal
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (p : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (z : PlaneNVBNode r) (i : Fin 3)
      (q : MvPolynomial (Fin 2) ℝ), q.totalDegree≤p →
      Real.sqrt (volume.real (a.nodeTriangle z).triangle.closedInterior) *
        ‖planeNVBFacetPolynomialTraceInternal (a.nodeTriangle z) i q‖^2 ≤
      C * ∫ x in (a.nodeTriangle z).triangle.closedInterior,
        (MvPolynomial.eval (fun j => x j) q)^2 := by
  obtain ⟨D,hD,hshape⟩ := a.facetBubble_edgeArea_internal
  let B : Fin r → Fin 3 → ℝ := fun root i =>
    Classical.choose ((a.val root).exists_fixedPolynomialFacetTraceEnergy_internal p i)
  have hB (root : Fin r) (i : Fin 3) :
      0<B root i ∧ ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree≤p →
      Real.sqrt (volume.real (a.val root).triangle.closedInterior) *
        ‖planeNVBFacetPolynomialTraceInternal (a.val root) i q‖^2 ≤
      B root i * ∫ x in (a.val root).triangle.closedInterior,
        (MvPolynomial.eval (fun j => x j) q)^2 :=
    Classical.choose_spec ((a.val root).exists_fixedPolynomialFacetTraceEnergy_internal p i)
  let S : ℝ := ∑ root : Fin r, ∑ i : Fin 3, B root i
  have hS : 0≤S := by
    dsimp [S]
    apply Finset.sum_nonneg
    intro root hr
    apply Finset.sum_nonneg
    intro i hi
    exact (hB root i).1.le
  have hB_le (root : Fin r) (i : Fin 3) : B root i≤S := by
    have hi : B root i≤∑ j : Fin 3,B root j :=
      Finset.single_le_sum (fun j _ => (hB root j).1.le) (Finset.mem_univ i)
    have hr : (∑ j : Fin 3,B root j)≤S := by
      dsimp [S]
      apply Finset.single_le_sum (fun root _ => Finset.sum_nonneg (fun j _ => (hB root j).1.le))
      exact Finset.mem_univ root
    exact hi.trans hr
  refine ⟨1+S*D^2,by positivity,?_⟩
  intro z i q hq
  let root := z.root
  let s := a.val root
  let t := a.nodeTriangle z
  let es := s.triangle.faceOpposite i
  let et := t.triangle.faceOpposite i
  have hface_s (j : Fin 2) : es.points j∈range s.triangle.points := by
    rw [s.triangle.faceOpposite_point_eq_point_succAbove]
    exact ⟨_,rfl⟩
  have hface_t (j : Fin 2) : et.points j∈range t.triangle.points := by
    rw [t.triangle.faceOpposite_point_eq_point_succAbove]
    exact ⟨_,rfl⟩
  have hdistinct_s : es.points 0≠es.points 1 := by
    intro he
    have he' : (0:Fin 2)=1 := es.independent.injective he
    exact (by decide : (0:Fin 2)≠1) he'
  have hdistinct_t : et.points 0≠et.points 1 := by
    intro he
    have he' : (0:Fin 2)=1 := et.independent.injective he
    exact (by decide : (0:Fin 2)≠1) he'
  have hLt : dist (et.points 0) (et.points 1) ≤
      D*Real.sqrt (volume.real t.triangle.closedInterior) :=
    (hshape z (et.points 0) (et.points 1)
      (hface_t 0) (hface_t 1) hdistinct_t).2
  have hHs : Real.sqrt (volume.real s.triangle.closedInterior) ≤
      D*dist (es.points 0) (es.points 1) := by
    simpa [s,PlaneNVBInitialV2.nodeTriangle,TwoDimNVBTriangle.descendant] using
      (hshape (⟨root,[]⟩ : PlaneNVBNode r) (es.points 0) (es.points 1)
        (hface_s 0) (hface_s 1) hdistinct_s).1
  have hpart := trace_transport_triangle s t p i (B root i) D
    (hB root i).1.le (by linarith) (hB root i).2 hLt hHs q hq
  have henergy : 0≤∫ x in t.triangle.closedInterior,
      (MvPolynomial.eval (fun j => x j) q)^2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  calc
    _ ≤ (B root i*D^2) * ∫ x in t.triangle.closedInterior,
          (MvPolynomial.eval (fun j => x j) q)^2 := hpart
    _ ≤ (1+S*D^2) * ∫ x in t.triangle.closedInterior,
          (MvPolynomial.eval (fun j => x j) q)^2 :=
      mul_le_mul_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_right (hB_le root i) (sq_nonneg D)]) henergy

end SpaceTimeOptimality.Optimality
