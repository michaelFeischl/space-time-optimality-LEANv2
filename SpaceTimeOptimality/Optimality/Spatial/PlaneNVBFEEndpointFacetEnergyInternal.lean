module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFacetInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEFacetInverseTransferInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEEndpointFacetEnergyTraceInternal

/-! Uniform bound on the full reduced length times the actual endpoint
complement energy of the planar directed facet jumps. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem hrightHistory
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (i : Fin I.slabCount)
    (z : PlaneNVBNode r) (hz : PlaneNVBTree.isInternalAt ((planeNVBReducedSpatialInternal I M i).val.refinement z.root) z.path) :
    PlaneNVBTree.isInternalAt ((M i).val.refinement z.root) z.path := by
  dsimp [planeNVBReducedSpatialInternal] at hz
  split at hz
  next h =>
    exact (((PlaneNVBMeshV2.commonCoarsening_characterization (M i) (M ⟨i.val+1,h⟩) _).mp rfl z).mp hz).1
  next => exact hz

private theorem endpointFactor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b c : ℝ) (h : b<c) (k : ℕ) (P : PolynomialModule ℝ E) (hp : ∀ m,k<m → P.coeff m=0) :
    ((c-b)/((k:ℝ)+1)^2)*‖PolynomialModule.eval c P‖^2 ≤ ‖heatPolynomialModule_evalLp_Ioc_internal b c h P‖^2 := by
  have pos : 0<((k:ℝ)+1)^2 := by positivity
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ pos).mpr ((heatPolynomialModule_endpoint_norm_sq_le_internal b c h k P hp).trans_eq (mul_comm _ _))

/-- On every outgoing-compatible FE trial the endpoint facet energy is
controlled with the full containing reduced triangle length. The uniform
coefficient is the stationary jump inverse constant of the initial forest. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feEndpointFacet_energy
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount) (B : planeNVBSlabFETrialInternal I M p k i),
      let N := M i
      let D := planeNVBReducedSpatialInternal I M i
      let S := planeNVBConformingFESubmoduleInternal p N
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      let H (n : Fin N.val.leafNodes.length) := (a.nodeTriangle
        (D.val.leafNodes.get (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
      (∑ e : N.directedFacetIndexInternal, H e.1 * ‖I.endpointComplementProjection i k.val _
        (planeNVBFEFacetJumpTimeInternal I N p B.val i e)‖^2) ≤
      C * ‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B.val)‖^2 := by
  let inverse := exists_shape_uniform_feFacetInverse p σ hσ
  let C := inverse.choose
  have hC : 0<C := inverse.choose_spec.1
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T I M k i B N D S b c h H
  let U := PolynomialModule.eval c B.val
  let V : planeNVBConformingFESubmoduleInternal p D := ⟨U.val,B.property.2⟩
  let W (m : Fin D.val.leafNodes.length) := (a.nodeTriangle (D.val.leafNodes.get m)).estimatorSizeInternal
  let fineEnergy (e : N.directedFacetIndexInternal) := ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U‖^2
  let coarseEnergy (e : D.directedFacetIndexInternal) := ‖D.facetFluxJumpInternal p e.1 e.2.1 e.2.2 V‖^2
  let P := PolynomialModule.map ℝ S.subtype B.val
  let X := heatPolynomialModule_evalLp_Ioc_internal b c h P
  let α := (c-b)/((k.val:ℝ)+1)^2
  have degree (m : ℕ) (hm : k.val<m) : P.coeff m=0 := by
    change S.subtype (B.val.coeff m)=0
    rw [B.property.1 m hm,map_zero]
  have value : PolynomialModule.eval c P=V.val := PolynomialModule.eval_map ℝ S.subtype B.val c
  have trace : α*‖V.val‖^2 ≤ ‖X‖^2 :=
    (congrArg (fun v : SpatialH10 ⟨2,by decide⟩ Ω => α*‖v‖^2) value.symm).trans_le
      (endpointFactor b c h k.val P degree)
  have spatial : (∑ e : D.directedFacetIndexInternal,W e.1*coarseEnergy e) ≤ C*‖V.val‖^2 :=
    inverse.choose_spec.2 a shape D V
  have hα : 0≤α := div_nonneg (sub_nonneg.mpr h.le) (sq_nonneg _)
  have hw (m : Fin D.val.leafNodes.length) : 0≤W m := Real.sqrt_nonneg _
  let history := hrightHistory I M i
  have parent (n : Fin N.val.leafNodes.length) :
      D.fineCell_coarseParentInternal N history n=planeNVBReducedCellIndexInternal I M i n :=
    (planeNVBReducedCell_existsUnique_internal I M i n).choose_spec.2 _ (D.fineCell_coarseParent_contains_internal N history n)
  have hU : D.coreFEFineLiftInternal N p history V=U := Subtype.ext rfl
  have regroup : (∑ e : N.directedFacetIndexInternal,H e.1*fineEnergy e) ≤
      ∑ e : D.directedFacetIndexInternal,W e.1*coarseEnergy e := by
    have Htransfer := D.coreFEFineFacetJump_weighted_sum_internal N history p V W hw
    have equality : (∑ e : N.directedFacetIndexInternal,H e.1*fineEnergy e) =
        ∑ e : N.directedFacetIndexInternal,W (D.fineCell_coarseParentInternal N history e.1)*
          ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (D.coreFEFineLiftInternal N p history V)‖^2 := by
      apply Finset.sum_congr rfl
      intro e _
      have weight : H e.1=W (D.fineCell_coarseParentInternal N history e.1) := congrArg W (parent e.1).symm
      have jump : fineEnergy e=‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (D.coreFEFineLiftInternal N p history V)‖^2 :=
        congrArg (fun q : planeNVBConformingFESubmoduleInternal p N => ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 q‖^2) hU.symm
      exact congrArg₂ (fun x y : ℝ => x*y) weight jump
    exact equality.trans_le Htransfer
  calc
    _ = α*∑ e : N.directedFacetIndexInternal,H e.1*fineEnergy e := planeNVBFEEndpointFacet_weightedTrace_internal I M p k i B
    _ ≤ α*(C*‖V.val‖^2) := mul_le_mul_of_nonneg_left (regroup.trans spatial) hα
    _ = C*(α*‖V.val‖^2) := mul_left_comm _ _ _
    _ ≤ C*‖X‖^2 := mul_le_mul_of_nonneg_left trace hC.le

/-- On every outgoing-compatible FE trial the endpoint facet energy is
controlled with the full containing reduced triangle length. The uniform
coefficient is the stationary jump inverse constant of the initial forest. -/
theorem PlaneNVBInitialV2.feEndpointFacet_energy_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T)
      (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount) (B : planeNVBSlabFETrialInternal I M p k i),
      let N := M i
      let D := planeNVBReducedSpatialInternal I M i
      let S := planeNVBConformingFESubmoduleInternal p N
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      let H (n : Fin N.val.leafNodes.length) := (a.nodeTriangle
        (D.val.leafNodes.get (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
      (∑ e : N.directedFacetIndexInternal, H e.1 * ‖I.endpointComplementProjection i k.val _
        (planeNVBFEFacetJumpTimeInternal I N p B.val i e)‖^2) ≤
      C * ‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B.val)‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feEndpointFacet_energy p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
