module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellGradientMemLpInternal
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! The physical vector `L²` class of the two partial derivatives of one
degree-at-most-`p` scalar bivariate polynomial on an NVB triangle. -/

public section

open MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

/-- Both component derivatives come from the same degree-at-most-p scalar
polynomial in the physical Euclidean coordinates. -/
@[expose] noncomputable def searchGradientMapInternal (B : TwoDimNVBTriangle) (p : ℕ) :
    restrictTotalDegree (Fin 2) ℝ p →ₗ[ℝ] Lp NVBPlane 2 (volume.restrict B.triangle.closedInterior) where
  toFun q := (searchCellGradientValue_memLp_internal B q.val).toLp _
  map_add' q z := by
    apply Lp.ext
    filter_upwards [(searchCellGradientValue_memLp_internal B (q+z)).coeFn_toLp,(searchCellGradientValue_memLp_internal B q).coeFn_toLp,
      (searchCellGradientValue_memLp_internal B z).coeFn_toLp,Lp.coeFn_add ((searchCellGradientValue_memLp_internal B q).toLp _)
      ((searchCellGradientValue_memLp_internal B z).toLp _)] with y h hq hz ha
    simp only [Submodule.coe_add] at *
    rw [h,ha,Pi.add_apply,hq,hz]
    ext i
    exact (congrArg (MvPolynomial.eval (fun j => y j)) ((pderiv i).map_add q.val z.val)).trans MvPolynomial.eval_add
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(searchCellGradientValue_memLp_internal B (c • q)).coeFn_toLp,(searchCellGradientValue_memLp_internal B q).coeFn_toLp,
      Lp.coeFn_smul c ((searchCellGradientValue_memLp_internal B q).toLp _)] with y h hq hs
    simp only [Submodule.coe_smul_of_tower,RingHom.id_apply] at *
    rw [h,hs,Pi.smul_apply,hq]
    ext i
    exact (congrArg (MvPolynomial.eval (fun j => y j)) ((pderiv i).map_smul c q.val)).trans
      (MvPolynomial.smul_eval _ _ _)

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
