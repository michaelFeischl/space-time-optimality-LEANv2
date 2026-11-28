module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPolynomialMemLpInternal

/-! Polynomial evaluation as an arclength L² class on one physical triangle edge. -/

@[expose] public section

open Set MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality

local notation "P" => MvPolynomial (Fin 2) ℝ

/-- Linear evaluation of each physical polynomial on arclength measure
of an actual face of the given triangle. -/
noncomputable def planeNVBFacetPolynomialTraceInternal (t : TwoDimNVBTriangle) (i : Fin 3) :
    P →ₗ[ℝ] Lp ℝ 2 ((μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) where
  toFun q := (planeNVBFacetPolynomial_memLp_internal t i q).toLp _
  map_add' q r := by
    apply Lp.ext
    filter_upwards [(planeNVBFacetPolynomial_memLp_internal t i (q+r)).coeFn_toLp,
      (planeNVBFacetPolynomial_memLp_internal t i q).coeFn_toLp,
      (planeNVBFacetPolynomial_memLp_internal t i r).coeFn_toLp,
      Lp.coeFn_add ((planeNVBFacetPolynomial_memLp_internal t i q).toLp _)
        ((planeNVBFacetPolynomial_memLp_internal t i r).toLp _)] with x he hq hr ha
    exact he.trans (by rw [MvPolynomial.eval_add,ha,Pi.add_apply,hq,hr])
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(planeNVBFacetPolynomial_memLp_internal t i (c • q)).coeFn_toLp,
      (planeNVBFacetPolynomial_memLp_internal t i q).coeFn_toLp,
      Lp.coeFn_smul c ((planeNVBFacetPolynomial_memLp_internal t i q).toLp _)] with x he hq ha
    exact he.trans (by rw [RingHom.id_apply,MvPolynomial.smul_eval,ha,Pi.smul_apply,hq,smul_eq_mul])

end SpaceTimeOptimality.Optimality
