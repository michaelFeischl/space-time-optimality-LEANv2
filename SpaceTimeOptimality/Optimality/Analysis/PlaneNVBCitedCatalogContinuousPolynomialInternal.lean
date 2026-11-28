module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedCatalogGraphErrorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTemporalCatalogIdentificationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTemporalLiftDerivativeInternal

/-! A continuous physical time polynomial on a catalog path and its broken
graph distance to the actual selected fine field. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem derivative_map_eval {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : V →L[ℝ] H)
    (P : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (PolynomialModule.map ℝ L.toLinearMap P)) =
      L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal _ t).unique
  have h (x : ℝ) : PolynomialModule.eval x (PolynomialModule.map ℝ L.toLinearMap P) =
      L (PolynomialModule.eval x P) := PolynomialModule.eval_map ℝ L.toLinearMap P x
  rw [funext h]
  exact L.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal P t)

private theorem derivative_eval_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P S : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P - S)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) -
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal S) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal (P - S) t).unique
  simp only [map_sub]
  exact (heatPolynomialModule_hasDerivAt_eval_internal P t).sub
    (heatPolynomialModule_hasDerivAt_eval_internal S t)

/-- Construct a continuous physical polynomial from the actual catalog
prices, original fine estimator and original data on a forward-graded path. -/
theorem planeNVBCited_catalogContinuousPolynomial_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (reliable : PlaneNVBCitedUniformReliabilityInternal (a := a) p k) :
    ∃ L : {c : ℝ // 0 < c}, ∀ (Cstb : {c : ℝ // 0 < c}) {T : {t : ℝ // 0 < t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c}) (F : P.ComparisonMeshInternal k Cg Cr),
    ∃ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      (∀ z : PlaneNVBNode r, PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
        ∃ q, PlaneNVBTree.isInternalAt ((F.val.spatial q).val.refinement z.root) z.path) ∧
      ∀ (_ : F.val.UsesMassProjectorStabilityInternal p Cstb)
        (_ : R.FullMassProjectorStabilityAtInternal p Cstb)
        (x : SpatialH10 n₂ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (F.val.spatial ⟨0,F.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P.time F.val.time C)
        (A : TimePartition T) (_ : A.IsForwardGraded Cg)
        (hnode : ∀ i : Fin A.slabCount, (A.cut i.castSucc,A.cut i.succ) ∈ C),
      let j := k.val-2
      let k' : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
      let poly := (planeNVB_projectedTime_existsUnique_internal F.val.time F.val.spatial j p x hx f).choose
      let trial : F.val.trialStageInternal p k' := ⟨poly,F.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
      let fine := (F.val.trialStageAmbientInternal p k' trial).2
      let v : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := fine.val.1
      let dv : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := fine.val.2.val.2
      let J := (spatialGelfandPivotCLMInternal n₂ Ω).comp (spatialH10ValueContinuousInternal n₂ Ω)
      let data := fun i : Fin A.slabCount => heatPracticalCatalogNodeDataInternal hC v f hf
        ⟨(A.cut i.castSucc,A.cut i.succ),hnode i⟩
      let B := fun i => heatTemporalPolynomial_ofCoeffs k.val (data i).1
      let first : Fin A.slabCount := ⟨0,A.slabCount_pos⟩
      let penalty := A.slabLength first * ‖x-PolynomialModule.eval 0 (B first)‖^2 +
        ∑ i : Fin A.slabCount, if hi : i.val+1 < A.slabCount then
          let next : Fin A.slabCount := ⟨i.val+1,hi⟩
          min (A.slabLength i) (A.slabLength next) * ‖PolynomialModule.eval (A.cut i.succ) (B i) -
            PolynomialModule.eval (A.cut i.succ) (B next)‖^2 else 0
      let η := F.val.measuredEstimatorInternal P.time j
        (planeNVBComparison_timeRefinement_internal P k Cg Cr F) p x hx f hf
      ∃ W : Fin A.slabCount → PolynomialModule ℝ (SpatialH10 n₂ Ω),
        (∀ i m, k.val < m → (W i).coeff m = 0) ∧
        (∀ i l, i.succ = l.castSucc → PolynomialModule.eval (A.cut i.succ) (W i) =
          PolynomialModule.eval (A.cut l.castSucc) (W l)) ∧
        PolynomialModule.eval 0 (W first) = x ∧
        (∑ i : Fin A.slabCount,
          ((∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ), ‖PolynomialModule.eval t (W i)-v t‖^2) +
           ∫ t in Ioo (A.cut i.castSucc) (A.cut i.succ),
             ‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))-dv t‖^2)) ≤
          200*(1+Cg.val^2)*max 1 (Cstb.val^2)*
            ((9+8*heatTemporalInverseSquaredConstantInternal k.val)*
              (2*L.val^2*η^2 + ∑ i : Fin A.slabCount, ((data i).2 : ℝ)) + penalty) := by
  obtain ⟨L,hL⟩ := planeNVBCited_catalogGraphError_internal p k reliable
  refine ⟨L,?_⟩
  intro Cstb T P Cg Cr F
  obtain ⟨R,hh,_,_,hR⟩ := planeNVB_temporalPhysicalLift_internal F.val.time F.val.spatial
  refine ⟨R,hh,?_⟩
  intro hs hRst x hx f hf C hC A hg hnode j k' poly trial fine v dv J data B first penalty η
  let S := planeNVBConformingFESubmoduleInternal p R
  obtain ⟨U,u,hU,hdeg,hcont,hclosed,hcan,hzero,hA⟩ := hR p Cstb hRst j x hx f
  obtain ⟨uI,Bs,G,Ws,hm,hG,hwdeg,hmatches,hwzero,hlift⟩ := hA A Cg hg
  have hid := planeNVB_temporalMoment_catalogIdentification_internal F.val P.time k hC p R x hx f hf
    u hcan A hnode uI Bs hm
  have hval : ⇑v =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => (u t).val := hid.1
  have hB (i) : PolynomialModule.map ℝ S.subtype (Bs i) = B i := (hid.2 i).1
  let W := fun i => PolynomialModule.map ℝ S.subtype (Ws i)
  have ev (Z : PolynomialModule ℝ S) (t : ℝ) :
      PolynomialModule.eval t (PolynomialModule.map ℝ S.subtype Z) =
        (PolynomialModule.eval t Z).val := PolynomialModule.eval_map ℝ S.subtype Z t
  have eb (i) (t : ℝ) : (PolynomialModule.eval t (Bs i)).val = PolynomialModule.eval t (B i) :=
    (ev _ _).symm.trans (congrArg (PolynomialModule.eval t) (hB i))
  have ew (i) (t : ℝ) : PolynomialModule.eval t (W i) = (PolynomialModule.eval t (Ws i)).val :=
    ev _ _
  refine ⟨W,?_,?_,?_,?_⟩
  · intro i m h
    change ((Ws i).coeff m).val = 0
    rw [hwdeg i m (by dsimp [j]; have := k.property; omega)]
    rfl
  · intro i l hil
    rw [ew,ew,hmatches _ _ hil]
  · rw [ew]; exact hwzero
  let openSlab := fun i : Fin A.slabCount => Ioo (A.cut i.castSucc) (A.cut i.succ)
  have hloc i : ⇑v =ᵐ[volume.restrict (openSlab i)] fun t => (u t).val :=
    hval.filter_mono (ae_mono (heatTimeSlabMeasure_le_global_internal T A i))
  let D := fun (Z : PolynomialModule ℝ S) t => PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal Z)
  let K := J.comp S.subtypeL
  have hder i : ∀ᵐ t ∂volume.restrict (openSlab i),
      K (G i t) = dv t - K (D (Bs i) t) := by
    filter_upwards [F.val.temporalLift_derivative_eq_internal p k' trial S U hU A i (Bs i) (G i) (hG i)] with t ht
    change K (G i t) = dv t - PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
      (PolynomialModule.map ℝ J.toLinearMap (PolynomialModule.map ℝ S.subtypeL.toLinearMap (Bs i)))) at ht
    simp only [derivative_map_eval] at ht
    change K (G i t) = dv t - J (S.subtypeL (PolynomialModule.eval t
      (heatPolynomialModuleDerivativeInternal (Bs i))))
    exact ht
  have hbase (i) :
      ((∫ t in openSlab i, ‖(u t-PolynomialModule.eval t (Bs i)).val‖^2) +
        ∫ t in openSlab i, ‖K (G i t)‖^2) =
      ((∫ t in openSlab i, ‖v t-PolynomialModule.eval t (B i)‖^2) +
        ∫ t in openSlab i, ‖dv t-PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
          (PolynomialModule.map ℝ J.toLinearMap (B i)))‖^2) := by
    congr 1
    · apply integral_congr_ae
      filter_upwards [hloc i] with t ht
      rw [ht,←eb]
      rfl
    · apply integral_congr_ae
      filter_upwards [hder i] with t ht
      rw [ht,derivative_map_eval,←hB i]
      change _ = ‖dv t-J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
        (PolynomialModule.map ℝ S.subtypeL.toLinearMap (Bs i))))‖^2
      rw [derivative_map_eval]; rfl
  have hbnd := hL Cstb P Cg Cr F hs x hx f hf hC A hnode
  have hsum := (Finset.sum_congr rfl fun i _ => hbase i).le.trans hbnd
  have hpen :
      A.slabLength first * ‖u 0 - PolynomialModule.eval 0 (Bs first)‖^2 +
        (∑ i : Fin A.slabCount, if hi : i.val+1 < A.slabCount then
          min (A.slabLength i) (A.slabLength ⟨i.val+1,hi⟩) *
            ‖PolynomialModule.eval (A.cut i.succ) (Bs i) -
              PolynomialModule.eval (A.cut i.succ) (Bs ⟨i.val+1,hi⟩)‖^2 else 0) = penalty := by
    dsimp only [penalty]
    congr 1
    · change _ * ‖(u 0).val - (PolynomialModule.eval 0 (Bs first)).val‖^2 = _
      rw [hzero,eb]
    · apply Finset.sum_congr rfl
      intro i _
      split <;> rename_i hi
      · change _ * ‖(PolynomialModule.eval (A.cut i.succ) (Bs i)).val -
            (PolynomialModule.eval (A.cut i.succ) (Bs ⟨i.val+1,hi⟩)).val‖^2 = _
        rw [eb,eb]
      · rfl
  have hcost (i) :
      ((∫ t in openSlab i, ‖PolynomialModule.eval t (W i)-v t‖^2) +
        ∫ t in openSlab i, ‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (W i)))-dv t‖^2) =
      ((∫ t in openSlab i, ‖(PolynomialModule.eval t (Ws i)-u t).val‖^2) +
        ∫ t in openSlab i, ‖K (D (Ws i-Bs i) t-G i t)‖^2) := by
    congr 1
    · apply integral_congr_ae
      filter_upwards [hloc i] with t ht
      rw [ew,ht]; rfl
    · apply integral_congr_ae
      filter_upwards [hder i] with t ht
      change ‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal
        (PolynomialModule.map ℝ S.subtypeL.toLinearMap (Ws i)))) - dv t‖^2 = _
      rw [derivative_map_eval,map_sub,ht]
      dsimp only [D]
      rw [derivative_eval_sub,map_sub]
      congr 2
      change K _ - _ = K _ - _ - (_ - _)
      abel
  calc
    _ = _ := Finset.sum_congr rfl (fun i _ => hcost i)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      exact add_le_add (le_add_of_nonneg_left (add_nonneg
        (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))) le_rfl)
    _ ≤ _ := hlift
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsum hpen.le) (by positivity)

end SpaceTimeOptimality.Optimality
