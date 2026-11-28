module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPolynomialTrace
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNormalPolynomialLinear

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetMeasureInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetDirectionalDerivativeInternal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Polynomial evaluation and normal derivative as true L² classes on
one-dimensional facets in the physical Euclidean plane. -/

@[expose] public section

open Set MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality

local notation "P" => MvPolynomial (Fin 2) ℝ

theorem planeNVBNormalPolynomialLinear_apply_internal (N : NVBPlane) (q : P) :
    planeNVBNormalPolynomialLinearInternal N q=planeNVBNormalPolynomialInternal N q := by
  simp [planeNVBNormalPolynomialLinearInternal,planeNVBNormalPolynomialInternal,smul_eq_C_mul]

theorem planeNVBFacetPolynomialTrace_ae_internal (t : TwoDimNVBTriangle) (i : Fin 3) (q : P) :
    ⇑(planeNVBFacetPolynomialTraceInternal t i q)=ᵐ[(μH[1]).restrict (t.triangle.faceOpposite i).closedInterior]
      fun x => MvPolynomial.eval (fun j => x j) q :=
  (planeNVBFacetPolynomial_memLp_internal t i q).coeFn_toLp

/-- Exact real squared norm, with the length Jacobian on [0,1]. -/
theorem planeNVBFacetPolynomialTrace_normSq_internal (t : TwoDimNVBTriangle) (i : Fin 3) (q : P) :
    let F := t.triangle.faceOpposite i
    ‖planeNVBFacetPolynomialTraceInternal t i q‖^2 =
      dist (F.points 0) (F.points 1)*∫ s in Icc (0:ℝ) 1,
        (MvPolynomial.eval (fun j => (AffineMap.lineMap (F.points 0) (F.points 1) s) j) q)^2 := by
  intro F
  let f := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q
  have hcont : Continuous f := q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
  let μ : Measure NVBPlane := (μH[1]).restrict F.closedInterior
  let v := planeNVBFacetPolynomialTraceInternal t i q
  have h : ‖v‖^2=∫ x,(f x)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [planeNVBFacetPolynomialTrace_ae_internal t i q] with x hx
    change inner ℝ (v x) (v x)=(f x)^2
    rw [Real.inner_apply,hx,sq]
  rw [h,show μ=planeNVBEdgeMeasureInternal (F.points 0) (F.points 1) from (t.facet_measure_internal i).1]
  exact planeNVBEdgeMeasure_integral_internal _ _ (fun x => (f x)^2) (hcont.pow 2).stronglyMeasurable

end SpaceTimeOptimality.Optimality
