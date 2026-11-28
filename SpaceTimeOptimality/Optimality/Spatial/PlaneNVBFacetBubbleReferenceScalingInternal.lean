module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleCoordinateInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialScalarGramLowerInternal

/-! Fixed-degree reference evaluation and physical area/edge mass
identities for the two-triangle facet bubble. -/

public section

open Set MeasureTheory Polynomial
open scoped RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- Evaluation anywhere on the closed unit edge is controlled by the
reference L² norm, with the degree fixed before the polynomial. -/
theorem planeNVBFacetBubble_referenceValue_internal (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ P : ℝ[X],P.natDegree≤d → ∀ s∈Icc (0:ℝ) 1,
      (P.eval s)^2≤C*∫ t in Icc (0:ℝ) 1,(P.eval t)^2 := by
  obtain ⟨δ,hδ,hg⟩ := heatTemporalScalarGram_lower_internal d 0 1 zero_lt_one
  let N : ℝ := (d:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  refine ⟨N^2/δ,by positivity,?_⟩
  intro P hP s hs
  let c := fun i : Fin (d+1) => P.coeff i
  have he t : P.eval t=∑ i : Fin (d+1),t^i.val*c i := by
    rw [eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP)]
    simpa only [c,mul_comm] using (Fin.sum_univ_eq_sum_range (fun i => P.coeff i*t^i) (d+1)).symm
  have hc := hg c
  simp_rw [←he] at hc
  rw [←integral_Ioc_eq_integral_Ioo,←integral_Icc_eq_integral_Ioc] at hc
  have hval : |P.eval s|≤N*‖c‖ := by
    rw [he]
    calc
      _ ≤ ∑ i : Fin (d+1),|s^i.val*c i| := Finset.abs_sum_le_sum_abs .. 
      _ ≤ ∑ _ : Fin (d+1),‖c‖ := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hs.1 i.val)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)).trans (norm_le_pi_norm c i)
      _ = _ := by simp [N]
  have hsquare := pow_le_pow_left₀ (abs_nonneg _) hval 2
  rw [sq_abs,mul_pow] at hsquare
  exact hsquare.trans <| calc
    N^2*‖c‖^2 = N^2/δ*(δ*‖c‖^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- Exact physical arclength norm for the same unweighted trace
polynomial used in the weighted extension on its owner. -/
theorem PlaneNVBFacetBubbleExtensionInternal.edge_normSq_internal
    (t : TwoDimNVBTriangle) (i : Fin 3) (P : ℝ[X]) :
    let edge := t.triangle.faceOpposite i
    let A := edge.points 0
    let B := edge.points 1
    let μ := (μH[1]).restrict edge.closedInterior
    ∀ (E : PlaneNVBFacetBubbleExtensionInternal t i A B P) (J : Lp ℝ 2 μ),
      (⇑J =ᵐ[μ] fun x => MvPolynomial.eval (fun j => x j) E.extension) →
      ‖J‖^2=dist A B*∫ s in Icc (0:ℝ) 1,(P.eval s)^2 := by
  intro edge A B μ E J hj
  let f := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) E.extension
  have hc : Continuous f := E.extension.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hn : ‖J‖^2=∫ x,f x^2 ∂μ := by
    rw [←real_inner_self_eq_norm_sq J,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hj] with x h
    rw [real_inner_self_eq_norm_sq,h,Real.norm_eq_abs,sq_abs]
  have hμ : μ=planeNVBEdgeMeasureInternal A B := (t.facet_measure_internal i).1
  rw [hn,hμ,planeNVBEdgeMeasure_integral_internal A B (fun x => f x^2) (hc.pow 2).stronglyMeasurable]
  change dist A B*(∫ s in Icc (0:ℝ) 1,(f (AffineMap.lineMap A B s))^2)=_
  simp_rw [show ∀ s,f (AffineMap.lineMap A B s)=P.eval s from fun s => (E.trace s).1]

/-- Both weighted extensions obey the same per-cell volume mass
bound, independently of the shape and the chosen edge ordering. -/
theorem planeNVBFacetBubble_cellMass_internal (d : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (P : ℝ[X]), P.natDegree≤d → ∀ (t : TwoDimNVBTriangle) (i : Fin 3)
      (A B : NVBPlane) (E : PlaneNVBFacetBubbleExtensionInternal t i A B P),
      (∫ x in t.triangle.closedInterior,(MvPolynomial.eval (fun j => x j) E.weighted)^2)
        ≤ volume.real t.triangle.closedInterior*(C*∫ s in Icc (0:ℝ) 1,(P.eval s)^2) := by
  obtain ⟨C,hC,h⟩ := planeNVBFacetBubble_referenceValue_internal d
  refine ⟨C,hC,?_⟩
  intro P hp t i A B E
  obtain ⟨a,b,_,_,hE,hW⟩ := E.barycentric
  let K := t.triangle.closedInterior
  let W := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) E.weighted
  let Z := C*∫ s in Icc (0:ℝ) 1,(P.eval s)^2
  have hc : Continuous W := E.weighted.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hK := t.triangle.isCompact_closedInterior
  have hpt x (hx : x∈K) : W x^2≤Z := by
    have h₁ := t.facetBubble_coord_bounds_internal hx a
    have h₂ := t.facetBubble_coord_bounds_internal hx b
    have hm := (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2
    change (MvPolynomial.eval (fun j => x j) E.weighted)^2≤_
    rw [hW,hE,mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) ((pow_le_pow_left₀ (mul_nonneg h₁.1 h₂.1) hm 2).trans_eq (by simp))).trans
      (h P hp _ h₂)
  have hi := setIntegral_mono_on (μ:=volume) ((hc.pow 2).continuousOn.integrableOn_compact hK)
    (continuous_const.continuousOn.integrableOn_compact hK (f:=fun _ => Z)) hK.measurableSet hpt
  simpa only [setIntegral_const,smul_eq_mul,Pi.pow_apply,W,Z] using hi

end SpaceTimeOptimality.Optimality
