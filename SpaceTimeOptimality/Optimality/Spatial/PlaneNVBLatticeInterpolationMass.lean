module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTriangleLagrangeInterpolation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedNodalBound
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTracePullbackInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal

/-! Area-normalized volume bounds for the physical triangular nodal interpolant. -/

public section

open Set MeasureTheory MvPolynomial

namespace SpaceTimeOptimality.Optimality

/-- The mass of the physical polynomial assembled from scalar nodal data,
divided by area, is bounded by a degree-only multiple of their sup norm squared. -/
theorem exists_uniform_lattice_interpolation_mass_bound {p : ℕ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : TwoDimNVBTriangle) (v : TwoDimNVBTriangle.LatticeIndex p → ℝ),
      (∫ x in B.triangle.closedInterior,
        (MvPolynomial.eval (fun j => x j) (B.interpolateLattice hp v).val)^2)
        ≤ C * volume.real B.triangle.closedInterior * ‖v‖^2 := by
  classical
  by_cases existsS : Nonempty TwoDimNVBTriangle
  · let S := existsS.some
    let V := S.searchPolynomialMapInternal p
    let T := (V.comp (S.interpolateLattice hp).toLinearMap).toContinuousLinearMap
    let A := volume.real S.triangle.closedInterior
    have hA : 0 < A := S.area_pos_internal
    let C := ‖T‖^2 / A + 1
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨C,hC,?_⟩
    intro B v
    let e := S.vertexAffineEquivInternal B
    let q := B.interpolateLattice hp v
    let Q : restrictTotalDegree (Fin 2) ℝ p :=
      ⟨planeNVBPolynomial_affinePullbackInternal e q.val,
        (mem_restrictTotalDegree _ _ _).mpr ((planeNVBPolynomial_affinePullback_degree_internal ..).trans
          ((mem_restrictTotalDegree _ _ _).mp q.property))⟩
    have nodal (b : TwoDimNVBTriangle.LatticeIndex p) :
        MvPolynomial.eval (fun j => S.latticePoint b j) Q.val = v b := by
      rw [show MvPolynomial.eval (fun j => S.latticePoint b j) Q.val =
          MvPolynomial.eval (fun j => e (S.latticePoint b) j) q.val from
        planeNVBPolynomial_affinePullback_eval_internal ..,
        show e (S.latticePoint b) = B.latticePoint b from S.vertexAffineEquiv_latticePoint B hp b]
      exact B.eval_interpolateLattice hp v b
    have equ : S.interpolateLattice hp v=Q := by
      rw [← S.interpolateLattice_polynomial hp Q]
      exact congrArg _ (funext fun b => (nodal b).symm)
    have norm : ‖V Q‖^2 = ∫ x in S.triangle.closedInterior, (MvPolynomial.eval (fun j => x j) Q.val)^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [S.searchPolynomialMap_ae_internal p Q] with x hx
      rw [Real.inner_apply,hx,sq]
    have bound := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2
    change ‖V (S.interpolateLattice hp v)‖^2 ≤ (‖T‖ * ‖v‖)^2 at bound
    rw [equ,norm,mul_pow] at bound
    let δ := |e.linear.toContinuousLinearEquiv.toContinuousLinearMap.det|
    have sc : δ*(∫ x in S.triangle.closedInterior, (MvPolynomial.eval (fun j => x j) Q.val)^2)
        ≤ δ*(‖T‖^2*‖v‖^2) := mul_le_mul_of_nonneg_left bound (abs_nonneg _)
    rw [S.vertexAffine_polynomialVolume_internal B q.val,S.vertexAffine_area_internal B]
    apply sc.trans
    have hle : ‖T‖^2 ≤ C*A := by dsimp [C]; rw [add_mul,div_mul_cancel₀ _ hA.ne']; linarith
    change δ*(‖T‖^2*‖v‖^2) ≤ C*(δ*A)*‖v‖^2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
  · exact ⟨1,zero_lt_one,fun B => (existsS ⟨B⟩).elim⟩

end SpaceTimeOptimality.Optimality
