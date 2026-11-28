module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalAcceptedLevel
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseHistoryInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalAcceptedComparisonInternal

/-! Every completed physical phase contracts, and every accepted level satisfies the all-mesh comparison. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

theorem planeNVBCited_completed_phase_comparison_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cs Cg Cr →
    ∀ (T : {t : ℝ // 0<t}) (gStar : ℕ),
    ∃ K : {c : ℝ // 1<c}, ∀ (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
      (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1}),
      lam.val≤μ.val/K.val →
      ∀ (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f),
      let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
      let Mesh := P.ComparisonMeshInternal k Cg Cr
      let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
      let hxAt := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
      let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxAt Q) f hf
      ∀ (A : Mesh) (pos : 0<η A),
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
      (∀ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        Relation.ReflTransGen phase (.inl A) (.inr (.inl ⟨F,C,B,s⟩)) →
        F.val.UsesMassProjectorStabilityInternal p Cs ∧
        (∀ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
          (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
            ∃ i,PlaneNVBTree.isInternalAt ((F.val.spatial i).val.refinement z.root) z.path) →
          R.FullMassProjectorStabilityAtInternal p Cs) ∧
        (∀ Q : Mesh,2*K.val*(Q.val.prismCount : ℝ)≤(B.val : ℝ) → Q.val.UsesMassProjectorStabilityInternal p Cs) ∧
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
      ∀ V : Mesh,Relation.ReflTransGen phase (.inl A) (.inr (.inr V)) →
        let cmp : NNReal := 12*⟨K.val,(zero_lt_one.trans K.property).le⟩
        η V≤μ.val*η A ∧ P.comparisonEstimatorInternal j Cg Cr p x hx f hf V≤
          (cmp : ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf cmp V.val.prismCount := by
  intro rel best T gStar
  obtain ⟨K,each⟩ := planeNVBCited_physical_accepted_comparison_internal a p j Cs Cg Cr uniformPatchBound hve sz rel best T gStar
  refine ⟨K,?_⟩
  intro P base θ μ lam rate x hx f hf k Mesh Catalog hxAt hI η A pos target phase projectors V completed cmp
  rcases completed.cases_tail with same | ⟨before,prior,last⟩
  · cases same
  · obtain ⟨_,action⟩ := last
    rcases before with nested | inner
    · exact False.elim action
    · rcases inner with ⟨F,C,B,s⟩ | accepted
      · obtain ⟨fine,walk⟩ := physical_phase_search_history_internal P j p Cg Cr gStar θ μ lam x hx f hf A pos
          (.inr (.inl ⟨F,C,B,s⟩)) prior F C B s rfl
        obtain ⟨sF,spatial,sQ,localSites⟩ := projectors F C B s prior
        obtain ⟨R,union,compare⟩ := each P base F
        have small : η F≤(target.val : ℝ)/K.val := calc
          _ ≤ lam.val*η A := fine
          _ ≤ (μ.val/K.val)*η A := mul_le_mul_of_nonneg_right rate pos.le
          _ = (target.val : ℝ)/K.val := by change (μ.val/K.val)*η A=(μ.val*η A)/K.val; ring
        have hsmall := (PlaneNVBSpaceTimeMeshV2.physicalMeasuredEstimator_eq_measuredEstimator_internal F.val P.time j (hI F) p x (hxAt F) f hf).symm.le.trans small
        obtain ⟨contract,optimal⟩ := compare sF (spatial R union) x hx f hf C target hsmall localSites (B,s) walk V action sQ
        refine ⟨?_,optimal⟩
        change ENNReal.ofReal _≤(target.val : ENNReal) at contract
        rw [← @ENNReal.ofReal_coe_nnreal target.val] at contract
        have hraw := (ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg target.val)).mp contract
        exact (PlaneNVBSpaceTimeMeshV2.physicalMeasuredEstimator_eq_measuredEstimator_internal V.val P.time j (hI V) p x (hxAt V) f hf).le.trans hraw
      · exact False.elim action

theorem physical_initial_comparison_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
    (adm : P.IsAdmissibleInternal Cg Cr) (c : NNReal) (hc : 1<c) :
    let A : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr := ⟨P,.refl,adm⟩
    P.comparisonEstimatorInternal j Cg Cr p x hx f hf A ≤
      (c : ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf c A.val.prismCount := by
  intro A
  have cpos := zero_lt_one.trans hc
  rw [show A.val.prismCount=P.prismCount from rfl,
    P.bestMeasured_initial_internal j Cg Cr p x hx f hf c (by exact_mod_cast hc),
    ENNReal.mul_top (by exact_mod_cast cpos.ne')]
  exact le_top


theorem planeNVBCited_all_accepted_levels_comparison_internal
    (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (p : {q : ℕ // 1≤q}) (j : ℕ)
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (hve : PlaneNVBLocalVeeserFamilyInternal a p) (sz : PlaneNVBLocalScottZhangFamilyInternal a p) :
    PlaneNVBCitedUniformReliabilityInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) →
    PlaneNVBCitedUniformQuasiBestInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cs Cg Cr →
    ∀ (T : {t : ℝ // 0<t}) (gStar : ℕ),
    ∃ K : {c : ℝ // 1<c}, ∀ (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
      (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1}),
      ∀ (adm : P.IsAdmissibleInternal Cg Cr), lam.val≤μ.val/K.val →
      ∀ (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f),
      let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
      let Mesh := P.ComparisonMeshInternal k Cg Cr
      let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
      let hxAt := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
      let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
      let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxAt Q) f hf
      let accepted := fun (A : Mesh) => IsPlaneNVBPhysicalAcceptedLevel P j p Cg Cr gStar θ μ lam x hx f hf adm A
      (∀ (A : Mesh),accepted A → ∀ pos : 0<η A,
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
      ∀ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        Relation.ReflTransGen phase (.inl A) (.inr (.inl ⟨F,C,B,s⟩)) →
        F.val.UsesMassProjectorStabilityInternal p Cs ∧
        (∀ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
          (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
            ∃ i,PlaneNVBTree.isInternalAt ((F.val.spatial i).val.refinement z.root) z.path) →
          R.FullMassProjectorStabilityAtInternal p Cs) ∧
        (∀ Q : Mesh,2*K.val*(Q.val.prismCount : ℝ)≤(B.val : ℝ) → Q.val.UsesMassProjectorStabilityInternal p Cs) ∧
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
      let cmp : NNReal := 12*⟨K.val,(zero_lt_one.trans K.property).le⟩
      ∀ A : Mesh,accepted A →
        (∀ V : Mesh,Relation.ReflTransGen (IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A)
          (.inl A) (.inr (.inr V)) → η V≤μ.val*η A) ∧
        P.comparisonEstimatorInternal j Cg Cr p x hx f hf A≤
          (cmp : ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf cmp A.val.prismCount := by
  intro rel best T gStar
  obtain ⟨K,all⟩ := planeNVBCited_completed_phase_comparison_internal a p j Cs Cg Cr uniformPatchBound hve sz rel best T gStar
  refine ⟨K,?_⟩
  intro P base θ μ lam adm rate x hx f hf k Mesh Catalog hxAt hI η accepted sites cmp
  have phaseResult (A : Mesh) (reachable : accepted A) (V : Mesh)
      (walk : Relation.ReflTransGen (IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A)
        (.inl A) (.inr (.inr V))) :
      η V≤μ.val*η A ∧ P.comparisonEstimatorInternal j Cg Cr p x hx f hf V≤
        (cmp : ENNReal)*P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf cmp V.val.prismCount := by
    have positive : 0<η A := by
      rcases walk.cases_head with impossible | ⟨_,first,_⟩
      · cases impossible
      · exact first.choose
    exact all P base θ μ lam rate x hx f hf A positive (sites A reachable positive) V walk
  intro A reachable
  refine ⟨fun V walk => (phaseResult A reachable V walk).1,?_⟩
  rcases Relation.ReflTransGen.cases_tail reachable with first | ⟨prev,prior,walk⟩
  · subst A
    have pos : (1 : NNReal)<⟨K.val,(zero_lt_one.trans K.property).le⟩ := K.property
    exact physical_initial_comparison_internal P j p Cg Cr x hx f hf adm cmp (by
      change (1 : NNReal)<12*⟨K.val,(zero_lt_one.trans K.property).le⟩
      exact pos.trans_le (le_mul_of_one_le_left zero_le (by norm_num)))
  · exact (phaseResult prev prior A walk).2

end SpaceTimeOptimality.Optimality
