module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedNodalInterpolation
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPolynomialFacetTracePullbackInternal
import Mathlib.Topology.ContinuousMap.Compact

/-! An affine-uniform estimate for the polynomially exact nodal functionals. -/

public section

open Set MeasureTheory TopologicalSpace MvPolynomial

namespace SpaceTimeOptimality.Optimality

private theorem polynomial_norm_sq (B : TwoDimNVBTriangle) (p : ℕ)
    (q : restrictTotalDegree (Fin 2) ℝ p) :
    ‖B.searchPolynomialMapInternal p q‖^2 =
      ∫ x in B.triangle.closedInterior, (MvPolynomial.eval (fun j => x j) q.val)^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [B.searchPolynomialMap_ae_internal p q] with x hx
  rw [Real.inner_apply,hx,sq]

private theorem fixed_nodal_bound (B : TwoDimNVBTriangle) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : restrictTotalDegree (Fin 2) ℝ p, ∀ z ∈ B.triangle.closedInterior,
      volume.real B.triangle.closedInterior * (MvPolynomial.eval (fun j => z j) q.val)^2 ≤
        C * ‖B.searchPolynomialMapInternal p q‖^2 := by
  let K := B.triangle.closedInterior
  let : CompactSpace K := isCompact_iff_compactSpace.mp B.triangle.isCompact_closedInterior
  let V := B.searchPolynomialMapInternal p
  let e := LinearEquiv.ofInjective V (B.searchPolynomialMap_injective_internal p)
  let P : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] C(K,ℝ) :=
    { toFun := fun q => ⟨fun x => MvPolynomial.eval (fun j => x.val j) q,
        (q.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))).comp continuous_subtype_val⟩
      map_add' := fun q w => by ext; simp
      map_smul' := fun a q => by ext; simp }
  let T := (P.comp ((restrictTotalDegree (Fin 2) ℝ p).subtype.comp e.symm.toLinearMap)).toContinuousLinearMap
  let b := volume.real K * ‖T‖^2
  have ha : 0≤volume.real K := ENNReal.toReal_nonneg
  have hb : 0≤b := mul_nonneg ha (sq_nonneg _)
  refine ⟨b+1,by linarith,?_⟩
  intro q z hz
  have hn := ((T (e q)).norm_coe_le_norm ⟨z,hz⟩).trans (T.le_opNorm (e q))
  have value : T (e q) ⟨z,hz⟩ = MvPolynomial.eval (fun j => z j) q.val := by simp [T,P,e]
  rw [value,Real.norm_eq_abs] at hn
  have sq := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs,mul_pow] at sq
  change _ ≤ ‖T‖^2*‖V q‖^2 at sq
  change volume.real K * _ ≤ (b+1)*‖V q‖^2
  apply (mul_le_mul_of_nonneg_left sq ha).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (show b ≤ b+1 by linarith) (sq_nonneg _)

/-- After normalization by the cell area, projected evaluation on any point
of any nondegenerate closed triangle is bounded by a degree-only constant. -/
theorem exists_uniform_projectedNodalValue_bound (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : TwoDimNVBTriangle) (z : NVBPlane), z ∈ B.triangle.closedInterior →
      ∀ f : Lp ℝ 2 (volume.restrict B.triangle.closedInterior),
        volume.real B.triangle.closedInterior * (B.projectedNodalValue p z f)^2 ≤ C*‖f‖^2 := by
  classical
  by_cases nonempty : Nonempty TwoDimNVBTriangle
  · let S := nonempty.some
    obtain ⟨C,hC,href⟩ := fixed_nodal_bound S p
    refine ⟨C,hC,?_⟩
    intro B z hz f
    let V := B.searchPolynomialMapInternal p
    let P := V.range.orthogonalProjectionOnto f
    obtain ⟨q,hq⟩ := P.property
    have nodal : B.projectedNodalValue p z f = MvPolynomial.eval (fun j => z j) q.val := by
      rw [← B.projectedNodalValue_polynomial p z q]
      change _ = (B.projectedNodalValue p z) (V q)
      rw [hq]
      change B.evalPolynomialRange p z P = B.evalPolynomialRange p z (V.range.orthogonalProjectionOnto P.val)
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    let F := S.vertexAffineEquivInternal B
    have hz' : z ∈ F '' S.triangle.closedInterior := S.vertexAffineEquiv_image_cell_internal B ▸ hz
    obtain ⟨w,hw,rfl⟩ := hz'
    let Q : restrictTotalDegree (Fin 2) ℝ p := ⟨planeNVBPolynomial_affinePullbackInternal F q.val,
      (mem_restrictTotalDegree _ _ _).mpr ((planeNVBPolynomial_affinePullback_degree_internal ..).trans
        ((mem_restrictTotalDegree _ _ _).mp q.property))⟩
    have bound := href Q w hw
    rw [polynomial_norm_sq] at bound
    let δ := |F.linear.toContinuousLinearEquiv.toContinuousLinearMap.det|
    have scaled := mul_le_mul_of_nonneg_left bound (show 0 ≤ δ from abs_nonneg _)
    have hp := S.vertexAffine_polynomialVolume_internal B q.val
    have ha := S.vertexAffine_area_internal B
    have hqnorm : ‖V q‖ ≤ ‖f‖ := by
      rw [hq]
      exact V.range.norm_orthogonalProjectionOnto_apply_le f
    have refval : MvPolynomial.eval (fun j => w j) Q.val = MvPolynomial.eval (fun j => F w j) q.val :=
      planeNVBPolynomial_affinePullback_eval_internal ..
    rw [refval,←mul_assoc] at scaled
    rw [nodal,ha]
    apply scaled.trans
    rw [mul_left_comm,←hp,←polynomial_norm_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqnorm 2) hC.le
  · exact ⟨1,zero_lt_one,fun B => (nonempty ⟨B⟩).elim⟩

end SpaceTimeOptimality.Optimality
