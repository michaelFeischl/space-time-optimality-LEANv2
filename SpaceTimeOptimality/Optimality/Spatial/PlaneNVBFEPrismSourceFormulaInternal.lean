module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellEndpointDataIdentityInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEPrismSpatialIndicatorInternal

/-! The physical per-prism estimator as volume, projected endpoint and original-data terms. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

/-- The endpoint-complement energy of the actual jump is its physical endpoint trace energy. -/
theorem plane_nvb_fe_facet_endpoint_energy_internal
    {Ω : TopologicalSpace.Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i) (e : (M i).directedFacetIndexInternal) :
    let N := M i
    let b := I.cut i.castSucc
    let c := I.cut i.succ
    let U := PolynomialModule.eval c B.val
    ‖I.endpointComplementProjection i k.val _ (planeNVBFEFacetJumpTimeInternal I N p B.val i e)‖^2 =
      ((c-b)/((k.val:ℝ)+1)^2)*‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 U‖^2 := by
  intro N b c U
  let h := I.cut_strictMono i.castSucc_lt_succ
  let α := (c-b)/((k.val:ℝ)+1)^2
  let J := N.facetFluxJumpInternal p e.1 e.2.1 e.2.2
  let Q := PolynomialModule.map ℝ J.toLinearMap B.val
  have deg (m : ℕ) (hm : k.val<m) : Q.coeff m=0 := by
    change J (B.val.coeff m)=0
    rw [B.property.1 m hm,map_zero]
  have value : PolynomialModule.eval c Q=J U := PolynomialModule.eval_map ℝ J.toLinearMap B.val c
  have endpoint := heatEndpointComplementProjection_polynomial_norm_sq_internal b c h k.val Q deg
  exact endpoint.trans (congrArg (fun q : Lp ℝ 2 ((μH[1]).restrict
    ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior) => α*‖q‖^2) value)

private theorem scalar_reassemble (h H r d e v w α : ℝ) :
    h^2*r+(H^2-h^2)*(d+α*e)+(v+α*w) =
      h^2*r+v+α*((H^2-h^2)*e+w)+(H^2-h^2)*d := by ring

/-- Every actual cell and interior facet, with the source endpoint and data terms. -/
theorem plane_nvb_fe_prism_spatial_indicator_source_formula_internal
    {Ω : TopologicalSpace.Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T)
    (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (i : Fin I.slabCount)
    (B : planeNVBSlabFETrialInternal I M p k i)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (n : Fin (M i).val.leafNodes.length) :
    let N := M i
    let C := (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior
    let Z := Lp ℝ 2 (volume.restrict C)
    let L : PolynomialModule ℝ Z → Lp Z 2 (volume.restrict (I.slab i)) :=
      heatPolynomialModule_evalLp_Ioc_internal (E := Z)
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    let R : Lp Z 2 (volume.restrict (I.slab i)) :=
      planeNVBFECellResidualTimeInternal I N p B.val f i n
    let hμ : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    let fI := ((Lp.memLp f).mono_measure hμ).toLp f
    let F : Lp Z 2 (volume.restrict (I.slab i)) := (N.cellL2RestrictionInternal (N.val.leafNodes.get n) (List.get_mem _ n)).compLp fI
    let h := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
    let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I M i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I M i n))).estimatorSizeInternal
    let α := (I.cut i.succ-I.cut i.castSucc)/((k.val:ℝ)+1)^2
    let U := PolynomialModule.eval (I.cut i.succ) B.val
    ∃ P Q : PolynomialModule ℝ Z,
      (∀ m,k.val<m → P.coeff m=0) ∧ (∀ m,k.val<m → Q.coeff m=0) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ m,k.val<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ m,k.val<m → U.coeff m=0) →
            ⟪R-L S,L U⟫_ℝ=0)) ↔ S=P) ∧
      (∀ S : PolynomialModule ℝ Z,
        ((∀ m,k.val<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ Z, (∀ m,k.val<m → U.coeff m=0) →
            ⟪F-L S,L U⟫_ℝ=0)) ↔ S=Q) ∧
      R-L P=F-L Q ∧
      (planeNVBFEPrismSpatialIndicatorSqInternal I M p k i B f n).val =
        h^2*‖R‖^2 +
        (∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
          h*‖planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩‖^2) +
        α*((H^2-h^2)*‖PolynomialModule.eval (I.cut i.succ) P‖^2 +
          ∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
            (H-h)*‖N.facetFluxJumpInternal p n l t U‖^2) +
        (H^2-h^2)*‖F-L Q‖^2 := by
  intro N C Z L R hμ fI F h H α U
  have hc := plane_nvb_fe_cell_residual_endpoint_data_identity_internal I M p k i B f n
  change ∃ P Q : PolynomialModule ℝ Z, _ at hc
  obtain ⟨P,Q,hP,hQ,hp,hq,hrem,he⟩ := hc
  refine ⟨P,Q,hP,hQ,hp,hq,hrem,?_⟩
  let v := ∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
    h*‖planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩‖^2
  let w := ∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
    (H-h)*‖N.facetFluxJumpInternal p n l t U‖^2
  have hs : (∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
      let J := planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩
      h*‖J‖^2+(H-h)*‖I.endpointComplementProjection i k.val _ J‖^2) = v+α*w := by
    calc
      _ = ∑ l : Fin 3, ∑ t : N.facetNeighborsInternal n l,
          (h*‖planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩‖^2 +
            α*((H-h)*‖N.facetFluxJumpInternal p n l t U‖^2)) := by
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro t _
        have he := plane_nvb_fe_facet_endpoint_energy_internal I M p k i B ⟨n,l,t⟩
        exact congrArg (h*‖planeNVBFEFacetJumpTimeInternal I N p B.val i ⟨n,l,t⟩‖^2+·)
          ((congrArg ((H-h)*·) he).trans (mul_left_comm _ _ _))
      _ = v+α*w := by
        simp only [Finset.sum_add_distrib,Finset.mul_sum,v,w]
  have hv := planeNVBFEPrismSpatialIndicatorSq_eq_internal I M p k i B f n
  change ‖I.endpointComplementProjection i k.val Z R‖^2 =
    ‖F-L Q‖^2+α*‖PolynomialModule.eval (I.cut i.succ) P‖^2 at he
  calc
    _ = h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val Z R‖^2+
        (v+α*w) := hv.trans (congrArg
          (h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val Z R‖^2+·) hs)
    _ = h^2*‖R‖^2+(H^2-h^2)*(‖F-L Q‖^2+α*‖PolynomialModule.eval (I.cut i.succ) P‖^2)+
        (v+α*w) := congrArg (fun e : ℝ => h^2*‖R‖^2+(H^2-h^2)*e+(v+α*w)) he
    _ = _ := scalar_reassemble h H _ _ _ v w α

end SpaceTimeOptimality.Optimality
