module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBOperationGeneratedProjectorMesh
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedPhysicalErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCitedPhysicalLocalApproximationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedPhysicalAugmentedInternal

import SpaceTimeOptimality.Optimality.Providers.PlanarInstanceOptimality

public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- Instance optimality and finite termination in dimension two, for every allowed
marking, search decision and minimizing path. The comparison constant is uniform
over the data, the accepted level and every permitted fine reduction factor. -/
theorem planeNVB_instanceOptimality :
    ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [boundedΩ : Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (adm : P.IsAdmissibleInternal Cg Cr) (gStar : ℕ)
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (Carea : {c : ℝ // 0<c})
    (projectors : ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      IsPlaneNVBOperationGeneratedProjectorMesh P j p Cg Cr gStar adm base M →
      ∀ (h : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
        (∀ z : planeNVBConformingFESubmoduleInternal p M,inner ℝ z.val.value.val w.val.value.val =
          inner ℝ z.val.value.val h) →
        M.fullInvAreaMassNormInternal w.val.value.val≤Carea.val*M.fullInvAreaMassNormInternal h ∧
          ∀ u : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω,u.value.val=h → ‖w‖≤Carea.val*‖u‖)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}),
    let n₂ : {dim : ℕ // 0<dim} := ⟨2,Nat.zero_lt_succ 1⟩
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let stableAt := fun (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (C : {c : ℝ // 0<c}) =>
      ∀ (h : SpatialL2 n₂ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
        (∀ z : planeNVBConformingFESubmoduleInternal p M,inner ℝ z.val.value.val w.val.value.val=inner ℝ z.val.value.val h) →
        M.fullInvDiameterMassNormInternal w.val.value.val ≤ C.val*M.fullInvDiameterMassNormInternal h ∧
          ∀ u : SpatialH10 n₂ Ω,u.value.val=h → ‖w‖≤C.val*‖u‖
    let uses := fun {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (C : {c : ℝ // 0<c}) => ∀ i : Fin Q.time.slabCount,
      stableAt (Q.spatial i) C ∧ stableAt (planeNVBReducedSpatialInternal Q.time Q.spatial i) C
    (∃ L : ℝ,1≤L ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (z : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
      (Metric.infDist z (planeNVBConformingFESubmoduleInternal p M : Set _))^2 ≤
        L * ∑ l : Fin M.val.leafNodes.length,
          let n := M.val.leafNodes.get l
          let g := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
            (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω z)
          ‖g-(a.nodeTriangle n).searchGradientProjectorInternal p.val g‖^2) →
    (∃ C : ℝ,0<C ∧ ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      ∃ J : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω →L[ℝ] planeNVBConformingFESubmoduleInternal p M,
      ∀ z, M.fullInvDiameterMassNormInternal (z.value.val-(J z).val.value.val)+‖J z‖≤C*‖z‖) →
    (∃ Λ1 Λ2 : ℝ, 0<Λ1 ∧ 0<Λ2 ∧
      ∀ (Cstb : {c : ℝ // 0<c}),
      ∀ {T : {t : ℝ // 0<t}} (Cg : {c : ℝ // 1≤c})
        (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (_hP : P.IsAdmissibleInternal Cg Cr)
        (Q : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr),
        uses P Cstb →
        uses Q.val Cstb →
      ∀ (x : SpatialH10 n₂ Ω)
        (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (S : Finset (Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)),
    let hxQ := P.first_fe_of_reachable_internal k Q.property.1 p hx
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),x.value.val) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let selected := fun (V : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (hxV : x∈planeNVBConformingFESpace p (V.spatial ⟨0,V.time.slabCount_pos⟩)) =>
      let poly := (planeNVB_projectedTime_existsUnique_internal V.time V.spatial j p x hxV f).choose
      let trial : V.trialStageInternal p k := ⟨poly,V.selectedPolynomial_mem_trialStage_internal p j x hxV f⟩
      (V.trialStageAmbientInternal p k trial).2
    let d := ‖coords (selected Q.val hxQ)-coords (selected P hx)‖
    let fineI := Q.val.physicalLocalIndicatorSq P.time j
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
    let coarseI := P.physicalLocalIndicatorSq P.time j Relation.ReflTransGen.refl p x hx f hf
    let parent := fun (b : Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)
        (q : Σ i : Fin Q.val.time.slabCount, Fin (Q.val.spatial i).val.leafNodes.length) =>
      Q.val.time.slab q.1⊆P.time.slab b.1 ∧
      (a.nodeTriangle ((Q.val.spatial q.1).val.leafNodes.get q.2)).triangle.closedInterior ⊆
        (a.nodeTriangle ((P.spatial b.1).val.leafNodes.get b.2)).triangle.closedInterior
    let fine := Real.sqrt (∑ q ∈ (@Finset.filter _ (fun q => ∃ b∈S,parent b q) (fun q => Classical.propDecidable (∃ b∈S,parent b q)) Finset.univ), (fineI (.inr q)).val)
    let coarse := Real.sqrt (∑ b∈S,(coarseI (.inr b)).val)
    (fine-coarse≤Λ1*d ∧
      ((∀ b∈S,∀ q,parent b q →
        let z := (P.spatial b.1).val.leafNodes.get b.2
        let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
        let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
        PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
          PlaneNVBTree.isInternalAt
            ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root) old.path) →
      fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse≤Λ2*d))) →
    (∀ Cs : {c : ℝ // 0<c},
    (∃ γ : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → uses Q Cs →
      (∀ P : Q.trialStageInternal p k,
    let V := SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let X := (Q.trialStageAmbientInternal p k P).2
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let initial := PolynomialModule.eval 0 (P.val first)
    let R := fun i : Fin Q.time.slabCount =>
      (Q.time.rightRadauInterpolation i (k.val-2) V
        ⟨fun t => PolynomialModule.eval t.val (P.val i),
          (heatTemporalPolynomial_eval_continuous_internal (P.val i)).comp continuous_subtype_val⟩).property.choose.val
    γ.val * Real.sqrt ((@Norm.norm (Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) MeasureTheory.Lp.instNorm X.val.2.val.2)^2+‖X.val.1‖^2+‖initial.value.val‖^2) ≤
      sSup (insert 0 {q : ℝ |
        ∃ (s : planeNVBConformingFESubmoduleInternal p (Q.spatial first))
          (ψ : Fin Q.time.slabCount → PolynomialModule ℝ V),
          (∀ i,
            (∀ n, (k.val-2)+1<n → (ψ i).coeff n=0) ∧
            (∀ t∈Q.time.slab i, PolynomialModule.eval t (ψ i)∈
              planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
            PolynomialModule.eval (Q.time.cut i.succ) (ψ i)∈
              planeNVBConformingFESubmoduleInternal p
                (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ∧
          ‖s.val.value.val‖^2+
            (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              ‖PolynomialModule.eval t (ψ i)‖^2)≤1 ∧
          q=|inner ℝ initial.value.val s.val.value.val +
            ∑ i, ((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
                (PolynomialModule.eval t (ψ i)).value.val) +
              (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
                inner ℝ (PolynomialModule.eval t (R i)) (PolynomialModule.eval t (ψ i))))|}) +
      Real.sqrt (Q.time.slabLength first)*‖initial‖))) →
    (∃ R : {c : ℝ // 0<c},∀ (Cs : {c : ℝ // 0<c}) {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (Q : P.ComparisonMeshInternal k Cg Cr),
      uses Q.val Cs →
      ∀ (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f),
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) (trace : SpatialL2 n₂ Ω) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),trace) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let u := (heat_source_equation_existsUnique_internal n₂ Ω T x f).choose
    let poly := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hx f).choose
    let trial : Q.val.trialStageInternal p k := ⟨poly,Q.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let selected := (Q.val.trialStageAmbientInternal p k trial).2
    let e := Q.val.physicalLocalIndicatorSq P.time j (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hx f hf
    (‖coords u x.value.val - coords selected x.value.val‖ ≤ R.val *
      (Real.sqrt (∑ i : Fin Q.val.time.slabCount,(e (.inl i)).val) +
       Real.sqrt (∑ i : Fin Q.val.time.slabCount,∑ l : Fin (Q.val.spatial i).val.leafNodes.length,
         (e (.inr ⟨i,l⟩)).val)))) →
    (∀ Cs : {c : ℝ // 0<c},
    (∃ K : {c : ℝ // 0<c},∀ {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Q : P.ComparisonMeshInternal k Cg Cr),uses Q.val Cs →
      ∀ (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) (trace : SpatialL2 n₂ Ω) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),trace) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let u := (heat_source_equation_existsUnique_internal n₂ Ω T x f).choose
    let poly := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hx f).choose
    let trial : Q.val.trialStageInternal p k := ⟨poly,Q.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let selected := (Q.val.trialStageAmbientInternal p k trial).2
    (∀ v : Q.val.trialStageInternal p k,
      let i : Fin Q.val.time.slabCount := ⟨0,Q.val.time.slabCount_pos⟩
      (PolynomialModule.eval (Q.val.time.cut i.castSucc) (v.val i)).value.val=x.value.val →
      ‖coords u x.value.val - coords selected x.value.val‖ ≤ K.val *
        ‖coords u x.value.val - coords (Q.val.trialStageAmbientInternal p k v).2 x.value.val‖))) →
    ∃ (K : {c : ℝ // 1≤c}) (Cinst : {c : NNReal // 1≤c}),
    ∀ (lam : {q : ℝ // 0<q ∧ q<1}),lam.val≤μ.val/K.val →
    ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f),
      let Mesh := P.ComparisonMeshInternal k Cg Cr
      let hxAt := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
      let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxAt Q) f hf
      let accepted := fun A : Mesh => IsPlaneNVBPhysicalAcceptedLevel P j p Cg Cr gStar θ μ lam x hx f hf adm A
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf
      ∀ A : Mesh,accepted A →
        ((0<η A) → Acc (fun later earlier => phase A earlier later) (.inl A) ∧
          (∃ U : Mesh, Relation.ReflTransGen (phase A) (.inl A) (.inr (.inr U))) ∧
          ∀ z,Relation.ReflTransGen (phase A) (.inl A) z →
            (∃ U : Mesh,z=.inr (.inr U)) ∨ ∃ next,phase A z next) ∧
        (∀ U : Mesh,Relation.ReflTransGen (phase A) (.inl A) (.inr (.inr U)) → η U≤μ.val*η A) ∧
        ENNReal.ofReal (η A) ≤ (Cinst.val : ENNReal) *
          sInf ((fun Q : Mesh => ENNReal.ofReal (η Q)) ''
            {Q : Mesh | (Cinst.val : ℝ)*(Q.val.prismCount : ℝ)≤(A.val.prismCount : ℝ)}) :=

by exact SpaceTimeOptimality.Optimality.Providers.planeNVB_instanceOptimality

end SpaceTimeOptimality.Optimality

