module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEEndpointLaplacianRegroupInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellLaplacianInverseInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab

/-! The full reduced-cell endpoint weight times the true endpoint-complement
energy of the active-cell polynomial Laplacians on a physical slab. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem scaledEndpoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b c : ℝ) (h : b<c) (k : ℕ) (P : PolynomialModule ℝ E) (hp : ∀ m,k<m → P.coeff m=0) :
    ((c-b)/((k:ℝ)+1)^2)*‖PolynomialModule.eval c P‖^2 ≤ ‖heatPolynomialModule_evalLp_Ioc_internal b c h P‖^2 := by
  have pos : 0<((k:ℝ)+1)^2 := by positivity
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ pos).mpr ((heatPolynomialModule_endpoint_norm_sq_le_internal b c h k P hp).trans_eq (mul_comm _ _))

/-- On every actual slab, the outgoing complement of the polynomial
Laplacian is controlled with the full reduced spatial area weight. The
sharp evaluation factor cancels its reciprocal from the complement energy. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feEndpointLaplacian_energy
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount) (B : planeNVBSlabFETrialInternal I M p k i),
      let N := M i
      let D := planeNVBReducedSpatialInternal I M i
      let parent := planeNVBReducedCellIndexInternal I M i
      let S := planeNVBConformingFESubmoduleInternal p N
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      (∑ n : Fin N.val.leafNodes.length,
        let H := (a.nodeTriangle (D.val.leafNodes.get (parent n))).estimatorSizeInternal
        let L := N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n)
        H^2 * ‖I.endpointComplementProjection i k.val _
          (heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ L B.val))‖^2) ≤
      C * ‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B.val)‖^2 := by
  let inverse := exists_shape_uniform_feCellLaplacianInverse p σ hσ
  let C := inverse.choose
  have hC : 0<C := inverse.choose_spec.1
  apply Exists.intro C
  apply And.intro hC
  intro Ω r a bounded shape T I M k i B N D parent S b c h
  let U := PolynomialModule.eval c B.val
  let V : planeNVBConformingFESubmoduleInternal p D := ⟨U.val,B.property.2⟩
  let A (m : Fin D.val.leafNodes.length) := volume.real (a.nodeTriangle (D.val.leafNodes.get m)).triangle.closedInterior
  let L (n : Fin N.val.leafNodes.length) := N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n)
  let J (m : Fin D.val.leafNodes.length) := D.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ m)
  let α := (c-b)/((k.val:ℝ)+1)^2
  let P := PolynomialModule.map ℝ S.subtype B.val
  let X := heatPolynomialModule_evalLp_Ioc_internal b c h P
  have degree (m : ℕ) (hm : k.val<m) : P.coeff m=0 := by
    change S.subtype (B.val.coeff m)=0
    rw [B.property.1 m hm,map_zero]
  have single (n : Fin N.val.leafNodes.length) :
      (a.nodeTriangle (D.val.leafNodes.get (parent n))).estimatorSizeInternal^2 *
        ‖I.endpointComplementProjection i k.val _ (heatPolynomialModule_evalLp_Ioc_internal b c h
          (PolynomialModule.map ℝ (L n) B.val))‖^2 = α*(A (parent n)*‖L n U‖^2) := by
    let t := a.nodeTriangle (D.val.leafNodes.get (parent n))
    let Q := PolynomialModule.map ℝ (L n) B.val
    have hQ (m : ℕ) (hm : k.val<m) : Q.coeff m=0 := by
      change L n (B.val.coeff m)=0
      rw [B.property.1 m hm,map_zero]
    have he : PolynomialModule.eval c Q=L n U := PolynomialModule.eval_map ℝ (L n) B.val c
    have projection : ‖I.endpointComplementProjection i k.val _ (heatPolynomialModule_evalLp_Ioc_internal b c h Q)‖^2 =
        α*‖PolynomialModule.eval c Q‖^2 :=
      heatEndpointComplementProjection_polynomial_norm_sq_internal b c h k.val Q hQ
    have area : t.estimatorSizeInternal^2=A (parent n) := Real.sq_sqrt t.area_pos_internal.le
    change t.estimatorSizeInternal^2 * ‖I.endpointComplementProjection i k.val _ (heatPolynomialModule_evalLp_Ioc_internal b c h Q)‖^2=_
    have hEval := congrArg (fun v : Lp ℝ 2 (volume.restrict
      (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior) => α*‖v‖^2) he
    exact (congrArg₂ (fun v w : ℝ => v*w) area (projection.trans hEval)).trans
      (mul_left_comm (A (parent n)) α (‖L n U‖^2))
  have regroup : (∑ n,A (parent n)*‖L n U‖^2) ≤ ∑ m,A m*‖J m V‖^2 :=
    planeNVBFEEndpointLaplacian_regroup_internal I M p k i B
  have spatial : (∑ m,A m*‖J m V‖^2) ≤ C*‖V.val‖^2 := (inverse.choose_spec.2 a shape D V).2
  have hα : 0≤α := div_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)
  have value : PolynomialModule.eval c P=V.val := PolynomialModule.eval_map ℝ S.subtype B.val c
  have trace : α*‖V.val‖^2 ≤ ‖X‖^2 :=
    (congrArg (fun v : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω => α*‖v‖^2) value.symm).trans_le
      (scaledEndpoint b c h k.val P degree)
  calc
    _ = ∑ n,α*(A (parent n)*‖L n U‖^2) := Finset.sum_congr rfl fun n _ => single n
    _ = α*∑ n,A (parent n)*‖L n U‖^2 := (Finset.mul_sum ..).symm
    _ ≤ α*(C*‖V.val‖^2) := mul_le_mul_of_nonneg_left (regroup.trans spatial) hα
    _ = C*(α*‖V.val‖^2) := mul_left_comm _ _ _
    _ ≤ C*‖X‖^2 := mul_le_mul_of_nonneg_left trace hC.le

/-- On every actual slab, the outgoing complement of the polynomial
Laplacian is controlled with the full reduced spatial area weight. The
sharp evaluation factor cancels its reciprocal from the complement energy. -/
theorem PlaneNVBInitialV2.feEndpointLaplacian_energy_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount) (B : planeNVBSlabFETrialInternal I M p k i),
      let N := M i
      let D := planeNVBReducedSpatialInternal I M i
      let parent := planeNVBReducedCellIndexInternal I M i
      let S := planeNVBConformingFESubmoduleInternal p N
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      (∑ n : Fin N.val.leafNodes.length,
        let H := (a.nodeTriangle (D.val.leafNodes.get (parent n))).estimatorSizeInternal
        let L := N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n)
        H^2 * ‖I.endpointComplementProjection i k.val _
          (heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ L B.val))‖^2) ≤
      C * ‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B.val)‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feEndpointLaplacian_energy p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
