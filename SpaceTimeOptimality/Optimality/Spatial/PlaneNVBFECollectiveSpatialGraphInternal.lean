module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEVolumePerturbationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEEndpointFacetEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialIndicatorInternal

/-! The complete zero-load spatial estimator, with both volume terms and
all directed face terms, is bounded by the physical slab graph energy. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- All actual spatial contributions on an admissible slab have one
uniform bound in the local V/V* graph energy. The outgoing compatibility
is the one contained in Y_I; there is no condition at the left endpoint. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feCollectiveSpatial_graph
    (p : {q : ℕ // 1≤q})
    (k : {q : ℕ // 2≤q}) (Cr : {c : ℝ // 0<c}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (_ : P.IsAdmissibleInternal Cg Cr)
      (i : Fin P.time.slabCount) (B : planeNVBSlabFETrialInternal P.time P.spatial p k i),
      let I := P.time
      let U := PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (P.spatial i)).subtype B.val
      let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
        (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (planeNVBFECollectiveSpatialIndicatorSqInternal I P.spatial p k i B 0).val ≤
        C*oneDimDirichletPolynomialEnergyInternal (I.cut i.castSucc) (I.cut i.succ) J U := by
  obtain ⟨Cv,hCv,volumeBound⟩ := exists_shape_uniform_feVolumePerturbation_graph p k Cr σ hσ
  obtain ⟨Cf,hCf,faceBound⟩ := exists_shape_uniform_feFacetInverse_time p σ hσ
  obtain ⟨Ce,hCe,endpointBound⟩ := exists_shape_uniform_feEndpointFacet_energy p σ hσ
  refine ⟨Cv+Cf+Ce,add_pos (add_pos hCv hCf) hCe,?_⟩
  intro Ω r a bounded shape T P Cg hP i B I U J
  let N := P.spatial i
  let b := I.cut i.castSucc
  let c := I.cut i.succ
  let e := I.cut_strictMono i.castSucc_lt_succ
  let X := heatPolynomialModule_evalLp_Ioc_internal b c e U
  let energy := oneDimDirichletPolynomialEnergyInternal b c J U
  let h (n : Fin N.val.leafNodes.length) :=
    (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
  let H (n : Fin N.val.leafNodes.length) :=
    (a.nodeTriangle ((planeNVBReducedSpatialInternal I P.spatial i).val.leafNodes.get
      (planeNVBReducedCellIndexInternal I P.spatial i n))).estimatorSizeInternal
  let V (n : Fin N.val.leafNodes.length) :=
    let R := planeNVBFECellResidualTimeInternal I N p B.val 0 i n
    (h n)^2*‖R‖^2+((H n)^2-(h n)^2)*‖I.endpointComplementProjection i k.val _ R‖^2
  let F (z : N.directedFacetIndexInternal) :=
    h z.1*‖planeNVBFEFacetJumpTimeInternal I N p B.val i z‖^2
  let E (z : N.directedFacetIndexInternal) :=
    ‖I.endpointComplementProjection i k.val _
      (planeNVBFEFacetJumpTimeInternal I N p B.val i z)‖^2
  let W (z : N.directedFacetIndexInternal) := (H z.1-h z.1)*E z
  have expand :
      (planeNVBFECollectiveSpatialIndicatorSqInternal I P.spatial p k i B 0).val =
        (∑ n,V n)+∑ z : N.directedFacetIndexInternal,(F z+W z) := by
    rw [planeNVBFECollectiveSpatialIndicatorSq_eq_internal]
    calc
      _ = ∑ n,(V n+∑ l : Fin 3,∑ s : N.facetNeighborsInternal n l,
          (F ⟨n,l,s⟩+W ⟨n,l,s⟩)) := by
        apply Finset.sum_congr rfl
        intro n _
        exact planeNVBFEPrismSpatialIndicatorSq_eq_internal I P.spatial p k i B 0 n
      _ = _ := by
        rw [Finset.sum_add_distrib,←N.directedFacet_sum_eq_nested_internal (fun z => F z+W z)]
  have volume : (∑ n,V n) ≤ Cv*energy := volumeBound a shape P Cg hP i B
  have faces : (∑ z : N.directedFacetIndexInternal,F z) ≤ Cf*‖X‖^2 :=
    faceBound a shape I i N B.val
  have outgoing : (∑ z : N.directedFacetIndexInternal,H z.1*E z) ≤ Ce*‖X‖^2 :=
    endpointBound a shape I P.spatial k i B
  have weights : (∑ z : N.directedFacetIndexInternal,W z) ≤
      ∑ z : N.directedFacetIndexInternal,H z.1*E z := by
    apply Finset.sum_le_sum
    intro z _
    exact mul_le_mul_of_nonneg_right
      (sub_le_self _ ((planeNVBReducedCell_size_internal I P.spatial i z.1).1.le))
      (sq_nonneg _)
  have valueEnergy : ‖X‖^2 ≤ energy := by
    rw [oneDimDirichletPolynomial_evalLp_sq_internal b c e U]
    exact le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg e.le (fun _ _ => sq_nonneg _))
  calc
    _ = (∑ n,V n)+(∑ z : N.directedFacetIndexInternal,F z)+∑ z : N.directedFacetIndexInternal,W z :=
      expand.trans ((congrArg (fun x : ℝ => (∑ n,V n)+x)
        (Finset.sum_add_distrib (s:=Finset.univ) (f:=F) (g:=W))).trans
        (add_assoc _ _ _).symm)
    _ ≤ Cv*energy+Cf*‖X‖^2+Ce*‖X‖^2 :=
      add_le_add (add_le_add volume faces) (weights.trans outgoing)
    _ ≤ Cv*energy+Cf*energy+Ce*energy :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left valueEnergy hCf.le))
        (mul_le_mul_of_nonneg_left valueEnergy hCe.le)
    _ = (Cv+Cf+Ce)*energy := by ring

/-- All actual spatial contributions on an admissible slab have one
uniform bound in the local V/V* graph energy. The outgoing compatibility
is the one contained in Y_I; there is no condition at the left endpoint. -/
theorem PlaneNVBInitialV2.feCollectiveSpatial_graph_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q})
    (k : {q : ℕ // 2≤q}) (Cr : {c : ℝ // 0<c}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (_ : P.IsAdmissibleInternal Cg Cr)
      (i : Fin P.time.slabCount) (B : planeNVBSlabFETrialInternal P.time P.spatial p k i),
      let I := P.time
      let U := PolynomialModule.map ℝ
        (planeNVBConformingFESubmoduleInternal p (P.spatial i)).subtype B.val
      let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
        (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (planeNVBFECollectiveSpatialIndicatorSqInternal I P.spatial p k i B 0).val ≤
        C*oneDimDirichletPolynomialEnergyInternal (I.cut i.castSucc) (I.cut i.succ) J U := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feCollectiveSpatial_graph p k Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
