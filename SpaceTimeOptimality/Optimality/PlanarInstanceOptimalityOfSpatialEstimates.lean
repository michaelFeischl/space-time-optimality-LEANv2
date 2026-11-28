module

public import SpaceTimeOptimality.Optimality.PlanarInstanceOptimality
public import SpaceTimeOptimality.Optimality.PlanarRevisedEstimates
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBQuasiBestOfAugmented
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedOfSpatialApproximation
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedPhysicalUniformErrorEstimatesInternal
import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedPhysicalSpatialEstimatesInternal

/-! Planar instance optimality with uniform augmented stability and quasi-best
approximation, reliability and spatial estimator reduction supplied by the companion proofs. -/

public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality

/-- The original planar heat algorithm satisfies instance optimality under the
remaining geometric, projector and Veeser approximation hypotheses. -/
theorem planeNVB_instanceOptimality_of_spatialEstimates :
    ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [_boundedΩ : Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (_uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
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
    (_projectors : ∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
      IsPlaneNVBOperationGeneratedProjectorMesh P j p Cg Cr gStar adm base M →
      ∀ (h : SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
        (∀ z : planeNVBConformingFESubmoduleInternal p M,inner ℝ z.val.value.val w.val.value.val =
          inner ℝ z.val.value.val h) →
        M.fullInvAreaMassNormInternal w.val.value.val≤Carea.val*M.fullInvAreaMassNormInternal h ∧
          ∀ u : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω,u.value.val=h → ‖w‖≤Carea.val*‖u‖)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}),
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    PlaneNVBLocalVeeserFamilyInternal a p →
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
by
  intro Ω r a boundedΩ p j Cg Cr patch T P adm gStar base Carea projectors θ μ k
    veeser
  have scottZhang := planeNVB_localScottZhangFamily a p
  have reliability := planeNVB_uniform_estimator_reliability a p j scottZhang
  have augmented (Cs) := planeNVB_uniform_augmented_of_spatialApproximation a p j Cs Cg Cr scottZhang
  apply planeNVB_instanceOptimality a p j Cg Cr patch P adm gStar base Carea projectors θ μ
    ((planeNVB_localization_physical_iff_internal a p).2 veeser)
    ((planeNVB_scottZhang_physical_iff_internal a p).2 scottZhang)
    ((planeNVB_cited_spatial_physical_iff_eligible_internal (a:=a) j p Cr).2
      (planeNVB_spatialEligibleRegularEstimates a j p Cr))
  · intro Cs
    obtain ⟨γ, bound⟩ := (planeNVB_physical_uniform_augmented_iff_internal (a:=a) p k Cs Cg Cr).2
      (augmented Cs)
    refine ⟨γ,?_⟩
    intro horizon Q regular sites
    exact bound Q regular fun i =>
      ⟨(planeNVB_diameter_projector_pair_bounds_iff_internal _ p Cs).1 (sites i).1,
       (planeNVB_diameter_projector_pair_bounds_iff_internal _ p Cs).1 (sites i).2⟩
  · exact (planeNVB_uniform_reliability_physical_iff_internal a p j).2 reliability
  · intro Cs
    exact (planeNVB_uniform_quasiBest_physical_iff_internal a p j Cs Cg Cr).2
      (planeNVB_uniform_quasiBest_of_augmented p j Cs Cg Cr (augmented Cs))

end SpaceTimeOptimality.Optimality
