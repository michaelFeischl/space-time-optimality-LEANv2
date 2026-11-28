module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalCoarseningTerminationInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseHistoryInternal

/-! Well-foundedness of the physical coarsening portion of a positive phase. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

theorem physical_phase_inner_accessible_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let Search := Σ F : Mesh, Σ C : Catalog F, {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    let hxQ := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
    ∀ (A : Mesh) (pos : 0<η A),
      let target : {t : NNReal // 0<t} := ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      let initialBudget : {b : ℕ // 0<b} := ⟨P.prismCount,P.prismCount_pos_internal⟩
      let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf A
      ∀ (F : Mesh) (C : Catalog F),
      let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
      let initial : Live := (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val)
      let coarse := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxQ F) f hf C gStar Cg Cr target
      let step := fun u v : Live => coarse (.inl u) (.inl v)
      let reached := Relation.ReflTransGen step initial
      WellFounded (fun y x : {u : Live // reached u} => step x.val y.val) →
      ∀ v : Live,reached v → Acc (fun later earlier => phase earlier later) (.inr (.inl ⟨F,C,v⟩)) := by
  intro k Mesh Catalog Search hxQ hI η A pos target initialBudget phase F C Live initial coarse step reached wf
  have terminal (V : Mesh) : Acc (fun later earlier => phase earlier later) (.inr (.inr V)) := by
    constructor
    intro next event
    exact False.elim event.choose_spec
  have all (u : {v : Live // reached v}) :
      Acc (fun later earlier => phase earlier later) (.inr (.inl ⟨F,C,u.val⟩)) := by
    induction u using wf.induction with
    | h u ih =>
      rcases u with ⟨⟨B,state⟩,history⟩
      constructor
      intro next event
      obtain ⟨_,edge⟩ := event
      rcases next with nested | inner
      · exact False.elim edge
      · rcases inner with ⟨F',C',B',s'⟩ | done
        · obtain ⟨same,acceptedStep⟩ := edge
          cases same
          exact ih ⟨(B',s'),history.tail acceptedStep⟩ acceptedStep
        · exact terminal done
  exact fun v hv => all ⟨v,hv⟩

theorem planeNVBCited_phaseInner_accessible_internal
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
      ∀ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        Relation.ReflTransGen phase (.inl A) (.inr (.inl ⟨F,C,B,s⟩)) →
        Acc (fun later earlier => phase earlier later) (.inr (.inl ⟨F,C,B,s⟩)) := by
  intro rel best T gStar
  obtain ⟨K,all⟩ := planeNVBCited_physical_coarsening_wellFounded_internal a p j Cs Cg Cr uniformPatchBound hve sz rel best T gStar
  refine ⟨K,?_⟩
  intro P base θ μ lam rate x hx f hf k Mesh Catalog hxAt hI η A pos target phase sites F C B s history
  obtain ⟨fine,walk⟩ := physical_phase_search_history_internal P j p Cg Cr gStar θ μ lam x hx f hf
    A pos (.inr (.inl ⟨F,C,B,s⟩)) history F C B s rfl
  obtain ⟨sF,overlay,stages⟩ := sites F C B s history
  obtain ⟨R,hR,termination⟩ := all P base F
  have small : η F≤(target.val : ℝ)/K.val := calc
    _ ≤ lam.val*η A := fine
    _ ≤ (μ.val/K.val)*η A := mul_le_mul_of_nonneg_right rate pos.le
    _ = (target.val : ℝ)/K.val := by change (μ.val/K.val)*η A=(μ.val*η A)/K.val; ring
  have hm := (PlaneNVBSpaceTimeMeshV2.physicalMeasuredEstimator_eq_measuredEstimator_internal F.val P.time j (hI F) p x (hxAt F) f hf).symm.le.trans small
  exact physical_phase_inner_accessible_internal P j p Cg Cr gStar θ μ lam x hx f hf A pos F C
    (termination sF (overlay R hR) x hx f hf C target hm stages) (B,s) walk

end SpaceTimeOptimality.Optimality
