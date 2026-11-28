module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalCoarseningHistoryInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalBudgetDecisionTotalInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInvariantsInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogResumeInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogContinuationInternal

/-! A reachable unfinished coarsening budget takes a step or returns its actual accepted physical mesh. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem physical_coarsening_progress_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (F : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr)
    (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx0 : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
    (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P.time F.val.time c})
    (gStar : ℕ)
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
      (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (target : {c : NNReal // 0<c}) (initialBudget : {b : ℕ // 0<b}) :
    let hxF := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal
      ⟨j+2,Nat.le_add_left 2 j⟩ F.property.1 p hx0
    let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    let initial : Live := (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val)
    let step := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x hxF f hf C gStar Cg Cr target
    ∀ v : Live,Relation.ReflTransGen step (.inl initial) (.inl v) →
      (∃ next : Live,step (.inl v) (.inl next)) ∨
      ∃ raw : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T,
        step (.inl v) (.inr raw) ∧
        ∃ U : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr,U.val=raw := by
  classical
  intro hxF Live initial step v reaches
  have project (z : Live ⊕ PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (walk : Relation.ReflTransGen step (.inl initial) z) :
      ∀ q : Live,z=.inl q → Relation.ReflTransGen (fun u t : Live => step (.inl u) (.inl t)) initial q := by
    induction walk with
    | refl =>
      intro q eq
      have same : initial=q := Sum.inl.inj eq
      cases same
      exact Relation.ReflTransGen.refl
    | @tail z z' walk event ih =>
      intro q eq
      cases eq
      cases z with
      | inl u => exact (ih u rfl).tail event
      | inr U => exact False.elim event
  have liveHistory := project (.inl v) reaches v rfl
  obtain ⟨⟨start,allPending,init,history⟩,_⟩ := planeNVBPhysicalCoarsening_history_internal
    P.time F.val j p x hxF f hf C gStar Cg Cr target initialBudget v liveHistory
  let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
    ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
  let w := planeNVBCatalogSearchCellTruncatedPriceInternal P.time F.val.time F.val.spatial j p x hxF f C
  by_cases empty : v.2.pending=∅
  · obtain ⟨chosen,accepted,decision⟩ :=
      (planeNVBPhysicalBudgetDecision_exists_of_completed_internal P F.val j p x hx0 hxF f hf C
        gStar Cg Cr base target initialBudget v.1 start v.2 init history empty).1
    cases accepted with
    | none =>
      have completed (node : {q : ℝ × ℝ // q∈C.val}) :
          v.2.stages node=.skipped ∨
          (∃ (memory : PlaneNVBCappedSearchMemory a) (mark : memory.LiveLeaf),v.2.stages node=.capped memory mark) ∨
          (∃ memory : PlaneNVBCappedSearchMemory a,v.2.stages node=.retained memory) := by
        apply PlaneNVBCappedSearchCatalogEvent.removed_stage_completed_of_all_pending_internal
          C.val floor w target v.1 start v.2 allPending history node
        rw [empty]
        exact Finset.notMem_empty node
      have histories (node : {q : ℝ × ℝ // q∈C.val}) :
          Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
            ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
            ⟨initialBudget,.ready⟩ ⟨v.1,v.2.stages node⟩ := by
        apply (init node).trans
        exact Relation.ReflTransGen.mono (fun _ _ event => event.2) _ _
          (PlaneNVBCappedSearchCatalogEvent.projected_local_history_from_start_internal
            C.val floor w target v.1 start v.2 history node)
      let doubled : {b : ℕ // 0<b} := ⟨2*v.1.val,Nat.mul_pos (by decide) v.1.property⟩
      obtain ⟨after,pending,resumes,_⟩ := PlaneNVBCappedSearchCatalogState.exists_doubled_resume_internal
        C.val floor w target initialBudget v.1 doubled v.2 completed histories rfl
      exact Or.inl ⟨(doubled,after),Or.inr ⟨⟨chosen,decision⟩,rfl,pending,resumes⟩⟩
    | some raw =>
      have acceptance : step (.inl v) (.inr raw) := ⟨chosen,decision⟩
      cases chosen with
      | none =>
        have impossible : (some raw : Option (PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T))=none := decision.2.2
        cases impossible
      | some path =>
        rcases decision.2.2 with ⟨_,impossible⟩ | ⟨_,href,hxU,measured⟩
        · cases impossible
        · rcases measured with ⟨_,same⟩ | ⟨_,impossible⟩
          · obtain ⟨_,_,_,⟨U,eqU⟩,_⟩ := planeNVBRetainedPath_realizedComparison_internal P F.val.time
              ⟨j+2,Nat.le_add_left 2 j⟩ C.property gStar Cg Cr base w target initialBudget v.1
              start v.2 init history path
            exact Or.inr ⟨raw,acceptance,U,eqU.trans (Option.some.inj same).symm⟩
          · cases impossible
  · have move : ∃ label next,PlaneNVBCappedSearchCatalogEvent C.val floor w target v.1 v.2 label next := by
      by_contra terminal
      exact empty ((PlaneNVBCappedSearchCatalogEvent.terminal_iff_pending_empty_internal
        C.val floor w target v.1 v.2).mp terminal)
    obtain ⟨label,next,event⟩ := move
    exact Or.inl ⟨(v.1,next),Or.inl ⟨rfl,label,event⟩⟩

end SpaceTimeOptimality.Optimality
