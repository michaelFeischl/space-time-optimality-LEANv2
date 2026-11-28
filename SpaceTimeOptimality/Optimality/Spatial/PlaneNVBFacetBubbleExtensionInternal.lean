module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubblePolynomialInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxOrientationInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleMassInternal

/-! Degree-controlled two-triangle extensions and arclength mass of the
quadratic face bubble for an actual planar finite-element flux jump. -/

public section

open Set MeasureTheory TopologicalSpace Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Two physical polynomials extending a reference face polynomial, with
the endpoint barycentric factors and the two exterior edge conditions. -/
structure PlaneNVBFacetBubbleExtensionInternal (t : TwoDimNVBTriangle) (i : Fin 3)
    (A B : NVBPlane) (P : ℝ[X]) where
  extension : MvPolynomial (Fin 2) ℝ
  weighted : MvPolynomial (Fin 2) ℝ
  degree_extension : extension.totalDegree≤P.natDegree
  degree_weighted : weighted.totalDegree≤P.natDegree+2
  barycentric : ∃ a b : Fin 3, t.triangle.points a=A ∧ t.triangle.points b=B ∧
    (∀ x : NVBPlane, MvPolynomial.eval (fun j => x j) extension=P.eval (t.facetBasisInternal.coord b x)) ∧
    ∀ x : NVBPlane, MvPolynomial.eval (fun j => x j) weighted=
      t.facetBasisInternal.coord a x*t.facetBasisInternal.coord b x*MvPolynomial.eval (fun j => x j) extension
  trace : ∀ s : ℝ, let z := AffineMap.lineMap A B s
    MvPolynomial.eval (fun j => z j) extension=P.eval s ∧
    MvPolynomial.eval (fun j => z j) weighted=s*(1-s)*P.eval s
  exterior : ∀ k : Fin 3, k≠i → ∀ x∈(t.triangle.faceOpposite k).closedInterior,
    MvPolynomial.eval (fun j => x j) weighted=0

/-- Reversing the order of the two endpoints replaces s by 1−s in
the reference trace and preserves its quadratic weight. -/
theorem PlaneNVBFacetBubbleExtensionInternal.reverse_trace
    {t : TwoDimNVBTriangle} {i : Fin 3} {A B : NVBPlane} {P : ℝ[X]}
    (E : PlaneNVBFacetBubbleExtensionInternal t i A B P) (s : ℝ) :
    let z := AffineMap.lineMap B A s
    MvPolynomial.eval (fun j => z j) E.extension=P.eval (1-s) ∧
    MvPolynomial.eval (fun j => z j) E.weighted=s*(1-s)*P.eval (1-s) := by
  intro z
  have h := E.trace (1-s)
  dsimp only at h
  rw [AffineMap.lineMap_apply_one_sub] at h
  exact ⟨h.1,h.2.trans (by ring)⟩

/-- The two polynomial lifts have the same physical bubble trace at
every shared-edge point, including the endpoints. -/
theorem PlaneNVBFacetBubbleExtensionInternal.weighted_eq_on_segment
    {t v : TwoDimNVBTriangle} {i j : Fin 3} {A B : NVBPlane} {P : ℝ[X]}
    (left : PlaneNVBFacetBubbleExtensionInternal t i A B P)
    (right : PlaneNVBFacetBubbleExtensionInternal v j A B P)
    {y : NVBPlane} (hy : y∈segment ℝ A B) :
    MvPolynomial.eval (fun l => y l) left.weighted=MvPolynomial.eval (fun l => y l) right.weighted := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s,_,rfl⟩ := hy
  exact (left.trace s).2.trans (right.trace s).2.symm

private theorem extension_exists (t : TwoDimNVBTriangle) (i : Fin 3) (A B : NVBPlane)
    (hA : A∈range (t.triangle.faceOpposite i).points) (hB : B∈range (t.triangle.faceOpposite i).points)
    (hne : A≠B) (P : ℝ[X]) : Nonempty (PlaneNVBFacetBubbleExtensionInternal t i A B P) := by
  rw [Affine.Simplex.range_faceOpposite_points] at hA hB
  obtain ⟨a,ha,ea⟩ := hA
  obtain ⟨b,hb,eb⟩ := hB
  have hab : a≠b := fun h => hne (ea.symm.trans ((congrArg t.triangle.points h).trans eb))
  obtain ⟨E,W,hE,hW,cE,cW,hline,hout⟩ := t.exists_facetBubbleExtension_internal i a b
    (Ne.symm (show a≠i from ha)) (Ne.symm (show b≠i from hb)) hab P
  exact ⟨⟨E,W,hE,hW,⟨a,b,ea,eb,cE,cW⟩,ea ▸ eb ▸ hline,hout⟩⟩

private theorem normal_degree {p : ℕ} (N : NVBPlane) (q : MvPolynomial (Fin 2) ℝ)
    (hq : q∈MvPolynomial.restrictTotalDegree (Fin 2) ℝ p) :
    (planeNVBNormalPolynomialInternal N q).totalDegree ≤ p-1 := by
  apply (MvPolynomial.mem_restrictTotalDegree _ _ _).mp
  change (∑ i : Fin 2, MvPolynomial.C (N i)*MvPolynomial.pderiv i q)∈_
  apply Submodule.sum_mem
  intro i _
  rw [← MvPolynomial.smul_eq_C_mul]
  apply Submodule.smul_mem
  intro m hm
  change m∈(MvPolynomial.pderiv i q).support at hm
  change m.sum (fun _ v => v)≤p-1
  have hs : m+Finsupp.single i 1∈q.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have h := hq hs
  change (m+Finsupp.single i 1).sum (fun _ v => v)≤p at h
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at h
  have hone : (Finsupp.single i 1).sum (fun (_ : Fin 2) (v : ℕ) => v)=1 := Finsupp.sum_single_index (by rfl)
  rw [hone] at h
  omega

private theorem reference_mass (p : ℕ) (P : ℝ[X]) (hp : P.natDegree≤p) :
    oneDimBubbleMassConstantInternal p * (∫ s in Icc (0:ℝ) 1,(P.eval s)^2) ≤
    ∫ s in Icc (0:ℝ) 1,s*(1-s)*(P.eval s)^2 := by
  let I : SpatialInterval := ⟨0,1,by norm_num⟩
  have h := I.cellBubble_mass_internal p P hp
  have e (s : ℝ) : I.cellBubblePolynomialInternal.eval s=s*(1-s) := by
    rw [I.cellBubble_eval_internal]; simp [I]
  simp only [e,I,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
  exact h

private theorem physical_mass (d : ℕ) (P : ℝ[X]) (hp : P.natDegree≤d)
    (t : TwoDimNVBTriangle) (i : Fin 3) (A B : NVBPlane) (E : PlaneNVBFacetBubbleExtensionInternal t i A B P)
    (q : MvPolynomial (Fin 2) ℝ)
    (h : ∀ s : ℝ, P.eval s=MvPolynomial.eval (fun j => AffineMap.lineMap A B s j) q) :
    let F := fun z : NVBPlane => MvPolynomial.eval (fun j => z j) q
    let W := fun z : NVBPlane => MvPolynomial.eval (fun j => z j) E.weighted
    oneDimBubbleMassConstantInternal d * (∫ z,F z^2 ∂planeNVBEdgeMeasureInternal A B) ≤
      ∫ z,F z*W z ∂planeNVBEdgeMeasureInternal A B := by
  intro F W
  have hF : Continuous F := q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hW : Continuous W := E.weighted.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  rw [planeNVBEdgeMeasure_integral_internal A B (fun z => F z^2) (hF.pow 2).stronglyMeasurable,
    planeNVBEdgeMeasure_integral_internal A B (fun z => F z*W z) (hF.mul hW).stronglyMeasurable]
  have fline s : F (AffineMap.lineMap A B s)=P.eval s := (h s).symm
  have prodline s : F (AffineMap.lineMap A B s)*W (AffineMap.lineMap A B s)=s*(1-s)*(P.eval s)^2 := by
    rw [fline,(show W (AffineMap.lineMap A B s)=_ from (E.trace s).2)]; ring
  simp only [smul_eq_mul]
  simp_rw [prodline]
  simp_rw [fline]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (reference_mass d P hp) dist_nonneg

/-- One reference polynomial for the actual signed normal jump gives
two trace-matching face-bubble extensions on the actual neighboring
triangles and a degree-only lower bound in their physical arclength. -/
theorem PlaneNVBMeshV2.facetFluxJump_bubbleExtensions_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {m : ℕ // 1≤m}) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let edge := t.triangle.faceOpposite i
    let A := edge.points 0
    let B := edge.points 1
    let μ := (μH[1]).restrict edge.closedInterior
    let jump := M.facetFluxJumpInternal p n i k u
    ∃ P : ℝ[X], P.natDegree≤p.val-1 ∧
    ∃ (left : PlaneNVBFacetBubbleExtensionInternal t i A B P)
      (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 A B P),
      (⇑jump =ᵐ[μ] fun y => MvPolynomial.eval (fun j => y j) left.extension) ∧
      (⇑jump =ᵐ[μ] fun y => MvPolynomial.eval (fun j => y j) right.extension) ∧
      oneDimBubbleMassConstantInternal (p.val-1) * ‖jump‖^2 ≤
        ∫ y,jump y*MvPolynomial.eval (fun j => y j) left.weighted ∂μ := by
  intro t v edge A B μ jump
  let q := M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) u
  let z := M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) u
  let J := planeNVBNormalPolynomialInternal (t.facetOutwardNormalInternal i) (q.val-z.val)
  let F := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) J
  have eJ : ⇑jump =ᵐ[μ] F := by
    change ⇑(planeNVBFacetPolynomialTraceInternal t i (planeNVBNormalPolynomialLinearInternal _ (q.val-z.val)))=ᵐ[μ] F
    rw [planeNVBNormalPolynomialLinear_apply_internal]
    exact planeNVBFacetPolynomialTrace_ae_internal t i J
  obtain ⟨P,hP,hline⟩ := planeNVBCellBubble_exists_linePolynomial_internal A B J
  have hp := hP.trans (normal_degree (t.facetOutwardNormalInternal i) _ (Submodule.sub_mem _ q.property z.property))
  have hN : A≠B := edge.independent.injective.ne (by decide)
  have ea : A ∈ range edge.points := mem_range_self 0
  have eb : B ∈ range edge.points := mem_range_self 1
  have hmatch := ((M.facetNeighbors_mem_internal n i k.val).mp k.property).2
  obtain ⟨left⟩ := extension_exists t i A B ea eb hN P
  obtain ⟨right⟩ := extension_exists v k.val.2 A B (hmatch ▸ ea) (hmatch ▸ eb) hN P
  have hμ : μ=planeNVBEdgeMeasureInternal A B := (t.facet_measure_internal i).1
  have hs : ∀ᵐ y ∂μ, y∈segment ℝ A B := by
    rw [hμ]
    have he : edge.closedInterior=segment ℝ A B := t.facet_closedInterior_eq_segment_internal i
    exact ae_restrict_mem (μ:=μH[1]) (he ▸ edge.isClosed_closedInterior.measurableSet)
  have traceEq {w : TwoDimNVBTriangle} {l : Fin 3} (E : PlaneNVBFacetBubbleExtensionInternal w l A B P) :
      ⇑jump =ᵐ[μ] fun y => MvPolynomial.eval (fun j => y j) E.extension := by
    filter_upwards [eJ,hs] with y hy hseg
    rw [segment_eq_image_lineMap] at hseg
    obtain ⟨s,_,rfl⟩ := hseg
    exact hy.trans ((hline s).symm.trans (E.trace s).1.symm)
  refine ⟨P,hp,left,right,traceEq left,traceEq right,?_⟩
  have hn : ‖jump‖^2=∫ y,(F y)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq jump,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [eJ] with y hy
    rw [real_inner_self_eq_norm_sq,hy,Real.norm_eq_abs,sq_abs]
  have hprod : (∫ y,jump y*MvPolynomial.eval (fun j => y j) left.weighted ∂μ)=
      ∫ y,F y*MvPolynomial.eval (fun j => y j) left.weighted ∂μ :=
    integral_congr_ae (eJ.mono fun y hy => congrArg (· * MvPolynomial.eval (fun j => y j) left.weighted) hy)
  rw [hn,hprod,hμ]
  exact physical_mass _ P hp t i A B left J hline

end SpaceTimeOptimality.Optimality
