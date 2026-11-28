module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellProjectorsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetPolynomialTraceInternal
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A fixed-cell finite-dimensional polynomial facet trace bound. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The actual physical-cell polynomial L² map is injective; an L²-zero
polynomial vanishes on the nonempty open triangle interior. -/
theorem TwoDimNVBTriangle.searchPolynomialMap_injective_internal
    (t : TwoDimNVBTriangle) (p : ℕ) :
    Function.Injective (t.searchPolynomialMapInternal p) := by
  intro q z he
  have hq := t.searchPolynomialMap_ae_internal p q
  have hz := t.searchPolynomialMap_ae_internal p z
  have hae : (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q.val) =ᵐ[volume.restrict t.triangle.closedInterior]
      (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) z.val) := by
    filter_upwards [hq,hz] with x hqx hzx
    exact hqx.symm.trans ((congrArg (fun v : Lp ℝ 2 (volume.restrict t.triangle.closedInterior) => v x) he).trans hzx)
  have hne : (interior t.triangle.closedInterior).Nonempty := by
    rw [← t.triangle.convexHull_eq_closedInterior]
    exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      (t.triangle.affineSpan_eq_top (by simp [NVBPlane]))
  have heq := heatCellPolynomial_ae_unique_of_interior_internal 2
    (⊤ : Opens NVBPlane) t.triangle.closedInterior (by simp) hne q.val z.val
    (by simpa only [Opens.coe_top,Measure.restrict_univ,Measure.restrict_restrict] using hae)
  exact Subtype.ext heq

/-- On one given full physical triangle, the facet trace of degree-bounded
polynomials is bounded by their actual cell L² value, with a constant
allowed to depend on this triangle. -/
theorem TwoDimNVBTriangle.exists_fixedPolynomialFacetTraceBound_internal
    (t : TwoDimNVBTriangle) (p : ℕ) (i : Fin 3) :
    ∃ C : ℝ, 0<C ∧ ∀ q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p,
      ‖planeNVBFacetPolynomialTraceInternal t i q.val‖ ≤
        C*‖t.searchPolynomialMapInternal p q‖ := by
  let f := t.searchPolynomialMapInternal p
  let e := LinearEquiv.ofInjective f (t.searchPolynomialMap_injective_internal p)
  let L : f.range →ₗ[ℝ] Lp ℝ 2 ((μH[1]).restrict (t.triangle.faceOpposite i).closedInterior) :=
    (planeNVBFacetPolynomialTraceInternal t i).comp
      ((MvPolynomial.restrictTotalDegree (Fin 2) ℝ p).subtype.comp e.symm.toLinearMap)
  let T := L.toContinuousLinearMap
  refine ⟨1+‖T‖,by positivity,?_⟩
  intro q
  have hT := T.le_opNorm (e q)
  have he : T (e q) = planeNVBFacetPolynomialTraceInternal t i q.val := by
    simp [T,L,e]
  rw [he] at hT
  have heq : ‖e q‖=‖f q‖ := rfl
  rw [heq] at hT
  exact hT.trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg T]) (norm_nonneg _))

/-- Exact physical area, Hausdorff-1 facet and cell-Lebesgue formulation
for one fixed triangle. The constant still depends on that triangle. -/
theorem TwoDimNVBTriangle.exists_fixedPolynomialFacetTraceEnergy_internal
    (t : TwoDimNVBTriangle) (p : ℕ) (i : Fin 3) :
    ∃ C : ℝ, 0<C ∧ ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree≤p →
      Real.sqrt (volume.real t.triangle.closedInterior) *
        ‖planeNVBFacetPolynomialTraceInternal t i q‖^2 ≤
          C * ∫ x in t.triangle.closedInterior,
            (MvPolynomial.eval (fun j => x j) q)^2 := by
  obtain ⟨B,hB,htrace⟩ := t.exists_fixedPolynomialFacetTraceBound_internal p i
  let h := Real.sqrt (volume.real t.triangle.closedInterior)
  refine ⟨1+h*B^2,by have := Real.sqrt_nonneg (volume.real t.triangle.closedInterior); positivity,?_⟩
  intro q hq
  let Q : MvPolynomial.restrictTotalDegree (Fin 2) ℝ p :=
    ⟨q,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hq⟩
  have hnorm := htrace Q
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at hsquare
  have hcell : ‖t.searchPolynomialMapInternal p Q‖^2 =
      ∫ x in t.triangle.closedInterior,
        (MvPolynomial.eval (fun j => x j) q)^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [t.searchPolynomialMap_ae_internal p Q] with x hx
    rw [Real.inner_apply,hx,sq]
  have hnon : 0≤‖t.searchPolynomialMapInternal p Q‖^2 := sq_nonneg _
  have hh : 0≤h := Real.sqrt_nonneg _
  change h*‖planeNVBFacetPolynomialTraceInternal t i q‖^2≤_
  rw [← hcell]
  calc
    h*‖planeNVBFacetPolynomialTraceInternal t i q‖^2 ≤
        h*(B^2*‖t.searchPolynomialMapInternal p Q‖^2) :=
      mul_le_mul_of_nonneg_left hsquare hh
    _ = (h*B^2)*‖t.searchPolynomialMapInternal p Q‖^2 := by ring
    _ ≤ (1+h*B^2)*‖t.searchPolynomialMapInternal p Q‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith) hnon

end SpaceTimeOptimality.Optimality
