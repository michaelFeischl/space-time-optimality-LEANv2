module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalNestedTerminationInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseProgressInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseAccessibilityInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalPhaseCoarseningTerminationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalLevelComparisonInternal

/-! Joint phase termination, contraction and level comparison under the individual physical projector bounds. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVB_joint_algorithm_estimate_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (veeser : PlaneNVBLocalVeeserFamilyInternal a p)
    (scottZhang : PlaneNVBLocalScottZhangFamilyInternal a p)
    (spatial : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a j p Cr)
    (augmented : PlaneNVBCitedUniformAugmentedInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ Cs Cg Cr)
    (reliability : PlaneNVBCitedUniformReliabilityInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩)
    (quasiBest : PlaneNVBCitedUniformQuasiBestInternal (a:=a) p ⟨j+2,Nat.le_add_left 2 j⟩ Cs Cg Cr)
    {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (adm : P.IsAdmissibleInternal Cg Cr) (gStar : ℕ)
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) :
    ∃ (K : {c : ℝ // 1≤c}) (Cinst : {c : NNReal // 1≤c}),
    ∀ (lam : {q : ℝ // 0<q ∧ q<1}),lam.val≤μ.val/K.val →
    ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f),
      let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
      let Mesh := P.ComparisonMeshInternal k Cg Cr
      let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
      let hxAt := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
      let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxAt Q) f hf
      let accepted := fun A : Mesh => IsPlaneNVBPhysicalAcceptedLevel P j p Cg Cr gStar θ μ lam x hx f hf adm A
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf
      (∀ A : Mesh,accepted A → ∀ Q : Mesh,
        Relation.ReflTransGen (fun V W => phase A (.inl V) (.inl W)) A Q →
        Q.val.UsesMassProjectorStabilityInternal p Cs) →
      (∀ A : Mesh,accepted A → ∀ pos : 0<η A,
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      ∀ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        Relation.ReflTransGen (phase A) (.inl A) (.inr (.inl ⟨F,C,B,s⟩)) →
        F.val.UsesMassProjectorStabilityInternal p Cs ∧
        (∀ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
          (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
            ∃ i,PlaneNVBTree.isInternalAt ((F.val.spatial i).val.refinement z.root) z.path) →
          R.FullMassProjectorStabilityAtInternal p Cs) ∧
        (∀ Q : Mesh,((Cinst.val : ℝ)/6)*(Q.val.prismCount : ℝ)≤(B.val : ℝ) → Q.val.UsesMassProjectorStabilityInternal p Cs) ∧
        let hxF := hxAt F
        let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
        let initial : Live := (⟨P.prismCount,P.prismCount_pos_internal⟩,PlaneNVBCappedSearchCatalogState.initial a C.val)
        let coarse := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x hxF f hf C gStar Cg Cr target
        let step := fun u v : Live => coarse (.inl u) (.inl v)
      ∀ u : Live,Relation.ReflTransGen step initial u → u.2.pending=∅ →
      let budget := u.1
      let state := u.2
      let β : {c : NNReal // 0<c} := ⟨(⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price target,
        (⟨budget,.ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
      let paths : Set (TimePartition T) := TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg
      let score : paths → NNReal := planeNVBPhysicalRetainedPathScore P.time F.val j p x hxF f hf C state Cg β
      ∀ path : paths,(∀ other : paths,score path≤score other) → score path≤target.val^2 →
      let node := fun i : Fin path.val.slabCount => (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
      let core := fun i => ((state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
      let U := planeNVBRetainedPathRealization state Cg path
      U.UsesMassProjectorStabilityInternal p Cs ∧
      (∀ i,(core i).localMassProjectorStableInternal p Cs.val) ∧
      (∀ i,((core (overlayPrevIndex i)).overlay (core i)).localMassProjectorStableInternal p Cs.val) ∧
      (∀ i,((core i).overlay (core (overlayNextIndex i))).localMassProjectorStableInternal p Cs.val)) →
      ∀ A : Mesh,accepted A →
        ((0<η A) → Acc (fun later earlier => phase A earlier later) (.inl A) ∧
          ∀ z,Relation.ReflTransGen (phase A) (.inl A) z →
            (∃ U : Mesh,z=.inr (.inr U)) ∨ ∃ next,phase A z next) ∧
        (∀ U : Mesh,Relation.ReflTransGen (phase A) (.inl A) (.inr (.inr U)) → η U≤μ.val*η A) ∧
        ENNReal.ofReal (η A) ≤ (Cinst.val : ENNReal) *
          sInf ((fun Q : Mesh => ENNReal.ofReal (η Q)) ''
            {Q : Mesh | (Cinst.val : ℝ)*(Q.val.prismCount : ℝ)≤(A.val.prismCount : ℝ)}) := by
  obtain ⟨Kc,comparison⟩ := planeNVBCited_all_accepted_levels_comparison_internal
    a p j Cs Cg Cr uniformPatchBound veeser scottZhang reliability quasiBest T gStar
  obtain ⟨Kt,termination⟩ := planeNVBCited_phaseInner_accessible_internal
    a p j Cs Cg Cr uniformPatchBound veeser scottZhang reliability quasiBest T gStar
  let K : {c : ℝ // 1≤c} := ⟨max Kc.val Kt.val,Kc.property.le.trans (le_max_left _ _)⟩
  let coeff : NNReal := ⟨Kc.val,(zero_lt_one.trans Kc.property).le⟩
  have one_coeff : (1 : NNReal)≤coeff := Kc.property.le
  let C : {c : NNReal // 1≤c} :=
    ⟨12*coeff,one_coeff.trans (le_mul_of_one_le_left zero_le (by norm_num))⟩
  refine ⟨K,C,?_⟩
  intro lam rate x hx f hf k Mesh Catalog hxAt hI η accepted phase nested sites
  have rateC : lam.val≤μ.val/Kc.val := rate.trans
    (div_le_div_of_nonneg_left μ.property.1.le (zero_lt_one.trans Kc.property) (le_max_left _ _))
  have rateT : lam.val≤μ.val/Kt.val := rate.trans
    (div_le_div_of_nonneg_left μ.property.1.le (zero_lt_one.trans Kt.property) (le_max_right _ _))
  have sizeFactor : (C.val : ℝ)/6=2*Kc.val := by
    change (12*Kc.val)/6=2*Kc.val
    ring
  have levels := comparison P base θ μ lam adm rateC x hx f hf
  have allLevels := levels (by
    intro A hA pos target ph F catalog B s reach
    obtain ⟨stableF,overlay,affordable,localSites⟩ := sites A hA pos F catalog B s reach
    refine ⟨stableF,overlay,?_,localSites⟩
    intro Q cost
    exact affordable Q (by rw [sizeFactor]; exact cost))
  intro A hA
  obtain ⟨contract,comp⟩ := allLevels A hA
  refine ⟨?_,contract,?_⟩
  · intro pos
    refine ⟨?_,physical_phase_reachable_progress_internal P j p Cg Cr gStar base θ μ lam x hx f hf A pos⟩
    apply physical_phase_accessible_of_nested_and_coarsening_internal P j p Cg Cr gStar θ μ lam x hx f hf A
    · exact planeNVBPhysicalPhase_no_infinite_nested_internal j p Cs Cg Cr spatial augmented reliability
        quasiBest θ μ lam P gStar x hx f hf A pos (nested A hA)
    · rintro ⟨F,catalog,B,s⟩ reach
      apply termination P base θ μ lam rateT x hx f hf A pos _ F catalog B s reach
      intro F' catalog' B' s' reach'
      obtain ⟨hF,hOverlay,_,hLocal⟩ := sites A hA pos F' catalog' B' s' reach'
      exact ⟨hF,hOverlay,hLocal⟩
  · have fnEq : P.comparisonEstimatorInternal j Cg Cr p x hx f hf=(fun Q : Mesh => ENNReal.ofReal (η Q)) := by
      funext Q
      exact congrArg ENNReal.ofReal
        (PlaneNVBSpaceTimeMeshV2.physicalMeasuredEstimator_eq_measuredEstimator_internal Q.val P.time j (hI Q) p x (hxAt Q) f hf).symm
    simpa only [PlaneNVBSpaceTimeMeshV2.bestMeasuredEstimatorInternal,fnEq] using comp

end SpaceTimeOptimality.Optimality
