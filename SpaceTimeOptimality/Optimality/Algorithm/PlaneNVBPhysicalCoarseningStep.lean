module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalBudgetDecision
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloor
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal

/-! One physical coarsening event on a fixed fine solve and positive phase target. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- A live budget performs exactly one catalog event, resumes the previous
search after a failed decision, or accepts the selected measured realization.
The parameters fix the fine solution, physical weights and target across all doublings. -/
@[expose] def IsPlaneNVBPhysicalCoarseningStep
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P F.time c})
    (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (target : {c : NNReal // 0<c})
    (before after : ({b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val) ⊕
      PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) : Prop :=
  let floor := fun I : {q : ℝ × ℝ // q∈C.val} => a.slabFloor gStar Cg Cr
    ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
  let w := planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C
  match before,after with
  | .inl (B,s),.inl (B',s') =>
    (B'=B ∧ ∃ label,PlaneNVBCappedSearchCatalogEvent C.val floor w target B s label s') ∨
      ((∃ choice,IsPlaneNVBPhysicalBudgetDecision P F j p x hx f hf C s Cg target B choice none) ∧
        B'.val=2*B.val ∧ s'.pending=Finset.univ ∧
        ∀ node,PlaneNVBCappedSearchEvent (floor node) (w node) target
          ⟨B,s.stages node⟩ .resume ⟨B',s'.stages node⟩)
  | .inl (B,s),.inr U =>
    ∃ choice,IsPlaneNVBPhysicalBudgetDecision P F j p x hx f hf C s Cg target B choice (some U)
  | .inr _,_ => False

end SpaceTimeOptimality.Optimality
