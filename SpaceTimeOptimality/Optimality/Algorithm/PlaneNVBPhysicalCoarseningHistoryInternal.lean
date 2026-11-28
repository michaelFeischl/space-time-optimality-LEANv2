module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalCoarseningStep
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCatalogHistoryPreviousFailureInternal

/-! The initialized physical catalog history and actual preceding failed budget. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- A physical coarsening walk exposes its current local histories and the actual
failed choice at the previous half-budget, when the budget has been doubled. -/
theorem planeNVBPhysicalCoarsening_history_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P F.time c})
    (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (target : {c : NNReal // 0<c})
    (initialBudget : {b : ℕ // 0<b}) :
  let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
  let initial : Live := (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C.val)
  let step := fun u v : Live => IsPlaneNVBPhysicalCoarseningStep P F j p x hx f hf C gStar Cg Cr target (.inl u) (.inl v)
  let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
    ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
  let w := planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C
  ∀ v : Live,Relation.ReflTransGen step initial v →
    (∃ start : PlaneNVBCappedSearchCatalogState a C.val,start.pending=Finset.univ ∧
      (∀ node,Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
        ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
        ⟨initialBudget,.ready⟩ ⟨v.1,start.stages node⟩) ∧
      Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchCatalogState a C.val =>
        ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target v.1 b label e) start v.2) ∧
    (v.1=initialBudget ∨ ∃ prev : Live,Relation.ReflTransGen step initial prev ∧
      (∃ chosen,IsPlaneNVBPhysicalBudgetDecision P F j p x hx f hf C prev.2 Cg target prev.1 chosen none) ∧
      v.1.val=2*prev.1.val) := by
  intro Live initial step floor w v reaches
  let failed (u : Live) := ∃ chosen,IsPlaneNVBPhysicalBudgetDecision P F j p x hx f hf C u.2 Cg target u.1 chosen none
  let fixed := fun (B : {b : ℕ // 0<b}) (s t : PlaneNVBCappedSearchCatalogState a C.val) =>
    ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target B s label t
  let events := fun (u v : Live) =>
    (v.1=u.1 ∧ fixed u.1 u.2 v.2) ∨
    (failed u ∧ v.1.val=2*u.1.val ∧ v.2.pending=Finset.univ ∧ ∀ node,
      PlaneNVBCappedSearchEvent (floor node) (w node) target ⟨u.1,u.2.stages node⟩ .resume ⟨v.1,v.2.stages node⟩)
  have eq : step=events := by
    funext u v
    rcases u with ⟨B,s⟩
    rcases v with ⟨B',s'⟩
    rfl
  rw [eq] at reaches ⊢
  exact planeNVBCatalog_history_and_previous_failure_internal C.val floor w target initialBudget failed v reaches

end SpaceTimeOptimality.Optimality
