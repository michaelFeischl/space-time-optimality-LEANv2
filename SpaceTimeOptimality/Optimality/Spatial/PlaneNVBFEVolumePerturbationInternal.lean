module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEVolumePerturbationFieldsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellLaplacianInverseTimeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEEndpointLaplacianEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabCellMassInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFETimeDerivativeEnergyInternal

/-! Physical zero-load cell residual terms of the planar spatial estimator
on an admissible slab, before replacing H-time-derivative energy by the graph norm. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem normSubSq {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans (by nlinarith only [sq_nonneg (‖x‖-‖y‖)])

private theorem residualWeights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Eout : E →L[ℝ] E) (x y : E) (h H : ℝ) (h₀ : 0≤h) (hh : h≤H) :
    h^2*‖x-y‖^2+(H^2-h^2)*‖Eout (x-y)‖^2 ≤
      2*((h^2*‖y‖^2+(H^2-h^2)*‖Eout y‖^2) + h^2*‖x‖^2 + H^2*‖Eout x‖^2) := by
  have hdiff : 0≤H^2-h^2 := sub_nonneg.mpr (pow_le_pow_left₀ h₀ hh 2)
  rw [map_sub]
  have ep := mul_le_mul_of_nonneg_right (sub_le_self (H^2) (sq_nonneg h)) (sq_nonneg ‖Eout x‖)
  calc
    _ ≤ h^2*(2*(‖x‖^2+‖y‖^2))+(H^2-h^2)*(2*(‖Eout x‖^2+‖Eout y‖^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (normSubSq x y) (sq_nonneg h))
        (mul_le_mul_of_nonneg_left (normSubSq (Eout x) (Eout y)) hdiff)
    _ = 2*((h^2*‖y‖^2+(H^2-h^2)*‖Eout y‖^2) + h^2*‖x‖^2 + (H^2-h^2)*‖Eout x‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl ep) (by norm_num)

/-- All volume and projected endpoint-volume contributions of the
actual zero-load residual on every triangle of an admissible slab. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feVolumePerturbation
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (_ : P.IsAdmissibleInternal Cg Cr)
      (k : {q : ℕ // 2≤q}) (i : Fin P.time.slabCount) (B : planeNVBSlabFETrialInternal P.time P.spatial p k i),
      let I := P.time
      let N := P.spatial i
      let S := planeNVBConformingFESubmoduleInternal p N
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let e := I.cut_strictMono i.castSucc_lt_succ
      let Q := PolynomialModule.map ℝ S.subtype B.val
      let V := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
      let w := V.compLp (heatPolynomialModule_evalLp_Ioc_internal b c e (heatPolynomialModuleDerivativeInternal Q))
      (∑ n : Fin N.val.leafNodes.length,
        let h := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
        let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I P.spatial i).val.leafNodes.get
          (planeNVBReducedCellIndexInternal I P.spatial i n))).estimatorSizeInternal
        let R := planeNVBFECellResidualTimeInternal I N p B.val 0 i n
        h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val _ R‖^2) ≤
      C*‖heatPolynomialModule_evalLp_Ioc_internal b c e Q‖^2 + 2*Cr.val*I.slabLength i*‖w‖^2 := by
  let ordinary := exists_shape_uniform_feCellLaplacianInverse_time p σ hσ
  let outgoing := exists_shape_uniform_feEndpointLaplacian_energy p σ hσ
  let C₁ := ordinary.choose
  let C₂ := outgoing.choose
  have h₁ : 0<C₁ := ordinary.choose_spec.1
  have h₂ : 0<C₂ := outgoing.choose_spec.1
  refine ⟨2*(C₁+C₂),by positivity,?_⟩
  intro Ω r a bounded shape T P Cg Cr hP k i B I N S b c e Q V w
  let D := planeNVBReducedSpatialInternal I P.spatial i
  let parent := planeNVBReducedCellIndexInternal I P.spatial i
  let t (n : Fin N.val.leafNodes.length) := a.nodeTriangle (N.val.leafNodes.get n)
  let h (n : Fin N.val.leafNodes.length) := (t n).estimatorSizeInternal
  let H (n : Fin N.val.leafNodes.length) := (a.nodeTriangle (D.val.leafNodes.get (parent n))).estimatorSizeInternal
  let X := heatPolynomialModule_evalLp_Ioc_internal b c e Q
  let L (n : Fin N.val.leafNodes.length) := heatPolynomialModule_evalLp_Ioc_internal b c e
    (PolynomialModule.map ℝ (N.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n)) B.val)
  let d (n : Fin N.val.leafNodes.length) := (N.cellL2RestrictionInternal _ (List.get_mem _ n)).compLp w
  let R (n : Fin N.val.leafNodes.length) := planeNVBFECellResidualTimeInternal I N p B.val 0 i n
  let E (n : Fin N.val.leafNodes.length) := I.endpointComplementProjection i k.val
    (Lp ℝ 2 (volume.restrict (t n).triangle.closedInterior))
  let derivTerm (n : Fin N.val.leafNodes.length) := (h n)^2*‖d n‖^2+((H n)^2-(h n)^2)*‖E n (d n)‖^2
  let lapTerm (n : Fin N.val.leafNodes.length) := volume.real (t n).triangle.closedInterior*‖L n‖^2
  let endTerm (n : Fin N.val.leafNodes.length) := (H n)^2*‖E n (L n)‖^2
  let Rterm (n : Fin N.val.leafNodes.length) := (h n)^2*‖R n‖^2+((H n)^2-(h n)^2)*‖E n (R n)‖^2
  have wmap := heatVolumePerturbation_evalLp_map_internal V b c e (heatPolynomialModuleDerivativeInternal Q)
  have hR (n : Fin N.val.leafNodes.length) : R n=L n-d n := by
    have formula := planeNVBFEVolumePerturbation_zeroResidual_internal I N p i B.val n
    exact formula.trans (congrArg (fun z => L n-(N.cellL2RestrictionInternal _ (List.get_mem _ n)).compLp z) wmap)
  have per (n : Fin N.val.leafNodes.length) : Rterm n ≤ 2*(derivTerm n+lapTerm n+endTerm n) := by
    have sizes := planeNVBReducedCell_size_internal I P.spatial i n
    have split := residualWeights (E n) (L n) (d n) (h n) (H n) sizes.1.le sizes.2
    have area : (h n)^2=volume.real (t n).triangle.closedInterior := Real.sq_sqrt (t n).area_pos_internal.le
    have eqR := congrArg (fun z => (h n)^2*‖z‖^2+((H n)^2-(h n)^2)*‖E n z‖^2) (hR n)
    refine eqR.trans_le (split.trans_eq ?_)
    exact congrArg (fun z : ℝ => 2*(derivTerm n+z*‖L n‖^2+endTerm n)) area
  have dBound : (∑ n,derivTerm n) ≤ Cr.val*I.slabLength i*‖w‖^2 :=
    P.slabCellWeightedEnergy_internal Cg Cr hP i k.val w
  have lBound : (∑ n,lapTerm n) ≤ C₁*‖X‖^2 := ordinary.choose_spec.2 a shape I i N B.val
  have eBound : (∑ n,endTerm n) ≤ C₂*‖X‖^2 := outgoing.choose_spec.2 a shape I P.spatial k i B
  change (∑ n,Rterm n) ≤ (2*(C₁+C₂))*‖X‖^2+2*Cr.val*I.slabLength i*‖w‖^2
  calc
    _ ≤ ∑ n,2*(derivTerm n+lapTerm n+endTerm n) := Finset.sum_le_sum fun n _ => per n
    _ = 2*((∑ n,derivTerm n)+(∑ n,lapTerm n)+(∑ n,endTerm n)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
    _ ≤ 2*(Cr.val*I.slabLength i*‖w‖^2+C₁*‖X‖^2+C₂*‖X‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add dBound lBound) eBound) (by norm_num)
    _ = _ := by ring

/-- All volume and projected endpoint-volume contributions of the
actual zero-load residual on every triangle of an admissible slab. -/
theorem PlaneNVBInitialV2.feVolumePerturbation_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (_ : P.IsAdmissibleInternal Cg Cr)
      (k : {q : ℕ // 2≤q}) (i : Fin P.time.slabCount) (B : planeNVBSlabFETrialInternal P.time P.spatial p k i),
      let I := P.time
      let N := P.spatial i
      let S := planeNVBConformingFESubmoduleInternal p N
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let e := I.cut_strictMono i.castSucc_lt_succ
      let Q := PolynomialModule.map ℝ S.subtype B.val
      let V := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
      let w := V.compLp (heatPolynomialModule_evalLp_Ioc_internal b c e (heatPolynomialModuleDerivativeInternal Q))
      (∑ n : Fin N.val.leafNodes.length,
        let h := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
        let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I P.spatial i).val.leafNodes.get
          (planeNVBReducedCellIndexInternal I P.spatial i n))).estimatorSizeInternal
        let R := planeNVBFECellResidualTimeInternal I N p B.val 0 i n
        h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val _ R‖^2) ≤
      C*‖heatPolynomialModule_evalLp_Ioc_internal b c e Q‖^2 + 2*Cr.val*I.slabLength i*‖w‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feVolumePerturbation p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

private theorem absorbDerivative (C R K A D d τ : ℝ) (hC : 0≤C) (hR : 0≤R)
    (hK : 0≤K) (hA : 0≤A) (hD : 0≤D) (bound : τ*d ≤ (D+K*A)/2) :
    C*A+2*R*τ*d ≤ (C+R*(1+K))*(A+D) := by
  have hb := mul_le_mul_of_nonneg_left bound (show 0≤2*R from mul_nonneg (by norm_num) hR)
  nlinarith only [hb,mul_nonneg hC hD,mul_nonneg hR hA,mul_nonneg (mul_nonneg hR hK) hD]

/-- The literal zero-load ordinary and endpoint volume contributions are
bounded by the local V/V* graph energy. No initial trace or facet term enters. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feVolumePerturbation_graph
    (p : {q : ℕ // 1≤q})
    (k : {q : ℕ // 2≤q}) (Cr : {c : ℝ // 0<c}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (_ : P.IsAdmissibleInternal Cg Cr) (i : Fin P.time.slabCount)
      (B : planeNVBSlabFETrialInternal P.time P.spatial p k i),
      let I := P.time
      let N := P.spatial i
      let U := PolynomialModule.map ℝ (planeNVBConformingFESubmoduleInternal p N).subtype B.val
      let Hmap := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
      let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp Hmap
      (∑ n : Fin N.val.leafNodes.length,
        let h := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
        let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I P.spatial i).val.leafNodes.get
          (planeNVBReducedCellIndexInternal I P.spatial i n))).estimatorSizeInternal
        let R := planeNVBFECellResidualTimeInternal I N p B.val 0 i n
        h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val _ R‖^2) ≤
      C*oneDimDirichletPolynomialEnergyInternal (I.cut i.castSucc) (I.cut i.succ) J U := by
  let source := exists_shape_uniform_feVolumePerturbation p σ hσ
  let C := source.choose
  let K := heatTemporalInverseSquaredConstantInternal k.val
  have hC : 0<C := source.choose_spec.1
  have hK : 0<K := heatTemporalInverseSquaredConstantInternal_pos k.val
  have hR : 0<Cr.val := Cr.property
  refine ⟨C+Cr.val*(1+K),by positivity,?_⟩
  intro Ω r a bounded shape T P Cg hP i B I N U Hmap J
  let b := I.cut i.castSucc
  let c := I.cut i.succ
  let e := I.cut_strictMono i.castSucc_lt_succ
  let dU := heatPolynomialModuleDerivativeInternal U
  let w := Hmap.compLp (heatPolynomialModule_evalLp_Ioc_internal b c e dU)
  let A := ∫ t in b..c, ‖PolynomialModule.eval t U‖^2
  let D := ∫ t in b..c, ‖J (PolynomialModule.eval t dU)‖^2
  have hA : 0≤A := intervalIntegral.integral_nonneg e.le (fun _ _ => sq_nonneg _)
  have hD : 0≤D := intervalIntegral.integral_nonneg e.le (fun _ _ => sq_nonneg _)
  have hm : ‖heatPolynomialModule_evalLp_Ioc_internal b c e U‖^2 = A :=
    oneDimDirichletPolynomial_evalLp_sq_internal b c e U
  have derivative : I.slabLength i*‖w‖^2 ≤ (D+K*A)/2 :=
    planeNVBFETimeDerivative_graphEnergy_internal I P.spatial p k i B
  have eq := congrArg (fun x : ℝ => C*x+2*Cr.val*I.slabLength i*‖w‖^2) hm
  exact ((source.choose_spec.2 a shape P Cg Cr hP k i B).trans_eq eq).trans
    (absorbDerivative C Cr.val K A D (‖w‖^2) (I.slabLength i) hC.le hR.le hK.le hA hD derivative)

/-- The literal zero-load ordinary and endpoint volume contributions are
bounded by the local V/V* graph energy. No initial trace or facet term enters. -/
theorem PlaneNVBInitialV2.feVolumePerturbation_graph_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q})
    (k : {q : ℕ // 2≤q}) (Cr : {c : ℝ // 0<c}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (_ : P.IsAdmissibleInternal Cg Cr) (i : Fin P.time.slabCount)
      (B : planeNVBSlabFETrialInternal P.time P.spatial p k i),
      let I := P.time
      let N := P.spatial i
      let U := PolynomialModule.map ℝ (planeNVBConformingFESubmoduleInternal p N).subtype B.val
      let Hmap := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
      let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp Hmap
      (∑ n : Fin N.val.leafNodes.length,
        let h := (a.nodeTriangle (N.val.leafNodes.get n)).estimatorSizeInternal
        let H := (a.nodeTriangle ((planeNVBReducedSpatialInternal I P.spatial i).val.leafNodes.get
          (planeNVBReducedCellIndexInternal I P.spatial i n))).estimatorSizeInternal
        let R := planeNVBFECellResidualTimeInternal I N p B.val 0 i n
        h^2*‖R‖^2+(H^2-h^2)*‖I.endpointComplementProjection i k.val _ R‖^2) ≤
      C*oneDimDirichletPolynomialEnergyInternal (I.cut i.castSucc) (I.cut i.succ) J U := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feVolumePerturbation_graph p k Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
