module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleRadialSamplingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleContractionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal

/-! Uniform weighted mass equivalence for all degree-p scalar
polynomials on every physical triangle in the plane. -/

public section

open Set Affine MeasureTheory

namespace SpaceTimeOptimality.Optimality

theorem planeNVBCellBubble_polynomialMass_internal (p : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (t : TwoDimNVBTriangle) (q : MvPolynomial (Fin 2) ℝ),q.totalDegree≤p →
      let v := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
      (∫ x in t.triangle.closedInterior,(v x)^2)≤C*∫ x in t.triangle.closedInterior,t.cellBubbleInternal x*(v x)^2 := by
  obtain ⟨s,w,hs,hsample⟩ := planeNVBCellBubble_radialSampling_internal p
  let A := ∑ i,(w i)^2
  let B := ∑ i,((s i)^2)⁻¹*216
  have ha : 0≤A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0≤B := Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by norm_num)
  refine ⟨1+A*B,by linarith only [mul_nonneg ha hb],?_⟩
  intro t q hq v
  let K := t.triangle.closedInterior
  let V := ∫ y in K,t.cellBubbleInternal y*(v y)^2
  let L := fun (i : Fin (p+1)) (x : NVBPlane) => AffineMap.lineMap t.triangle.centroid x (s i)
  have hK : IsCompact K := t.triangle.isCompact_closedInterior
  have hv : Continuous v := q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  have hL (i) : Continuous (L i) := by
    simp only [L,AffineMap.lineMap_apply_module]
    fun_prop
  have hm (i) : IntegrableOn (fun x => v (L i x)^2) K := ((hv.comp (hL i)).pow 2).continuousOn.integrableOn_compact hK
  have hsamp (x) : (v x)^2≤A*∑ i,(v (L i x))^2 := by
    change (MvPolynomial.eval (fun j => x j) q)^2≤_
    rw [hsample q hq t.triangle.centroid x]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => v (L i x))
  have hsampleI : (∫ x in K,(v x)^2)≤∫ x in K,A*(∑ i,(v (L i x))^2) :=
    integral_mono ((hv.pow 2).continuousOn.integrableOn_compact hK) ((integrable_finsetSum _ fun i _ => hm i).const_mul A) hsamp
  have hmass (i) : (∫ x in K,(v (L i x))^2)≤((s i)^2)⁻¹*216*V :=
    t.cellBubble_contracted_mass_internal (s i) (hs i).1 (hs i).2 v hv
  have hV : 0≤V := setIntegral_nonneg hK.measurableSet (fun x hx => mul_nonneg (t.cellBubble_bounds_internal x hx).1 (sq_nonneg _))
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hm i)] at hsampleI
  have hB : (∑ i,((s i)^2)⁻¹*216*V)=B*V := (Finset.sum_mul _ _ _).symm
  exact hsampleI.trans ((mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun i _ => hmass i)).trans_eq hB) ha).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith : A*B≤1+A*B) hV)))

theorem planeNVBCellBubble_projectedMass_internal (p : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ (t : TwoDimNVBTriangle) (g : Lp ℝ 2 (volume.restrict t.triangle.closedInterior)),
      g∈(t.searchPolynomialMapInternal p).range →
      ‖g‖^2≤C*∫ x in t.triangle.closedInterior,t.cellBubbleInternal x*(g x)^2 := by
  obtain ⟨C,hC,h⟩ := planeNVBCellBubble_polynomialMass_internal p
  refine ⟨C,hC,?_⟩
  rintro t _ ⟨q,rfl⟩
  let v := t.searchPolynomialMapInternal p q
  let g := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q.val
  have he : ⇑v=ᵐ[volume.restrict t.triangle.closedInterior] g := t.searchPolynomialMap_ae_internal p q
  have hn : ‖v‖^2=∫ x in t.triangle.closedInterior,(g x)^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [real_inner_self_eq_norm_sq,hx,Real.norm_eq_abs,sq_abs]
  have hb : (∫ x in t.triangle.closedInterior,t.cellBubbleInternal x*(g x)^2)=
      ∫ x in t.triangle.closedInterior,t.cellBubbleInternal x*(v x)^2 :=
    integral_congr_ae (he.mono fun x hx => congrArg (fun z : ℝ => t.cellBubbleInternal x*z^2) hx.symm)
  exact hn.le.trans ((h t q.val ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property)).trans_eq (congrArg (C*·) hb))

end SpaceTimeOptimality.Optimality
