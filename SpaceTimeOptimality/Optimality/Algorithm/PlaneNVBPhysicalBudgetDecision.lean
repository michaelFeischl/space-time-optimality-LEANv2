module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalRetainedPathScore
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathRealization
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchHistoryInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalMeasuredEstimator

/-! The path choice and measured decision at the end of one physical search budget. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- One completed budget records its actual minimizing tie and either accepts
the measured three-neighbor mesh or requests the next doubled budget. -/
@[expose] def IsPlaneNVBPhysicalBudgetDecision
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (F.spatial ⟨0,F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog ⟨j+2,Nat.le_add_left 2 j⟩ P F.time c})
    (state : PlaneNVBCappedSearchCatalogState a C.val) (Cg : {c : ℝ // 1≤c})
    (target : {c : NNReal // 0<c}) (budget : {b : ℕ // 0<b})
    (chosen : Option (TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg))
    (accepted : Option (PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)) : Prop :=
  let ready : PlaneNVBCappedSearchState a := ⟨budget,.ready⟩
  let β : {c : NNReal // 0<c} := ⟨ready.price target,ready.price_pos target⟩
  let score := planeNVBPhysicalRetainedPathScore P F j p x hx f hf C state Cg β
  state.pending=∅ ∧
    match chosen with
    | none => (TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg)=∅ ∧ accepted=none
    | some path =>
      (∀ competitor,score path≤score competitor) ∧
        ((target.val^2<score path ∧ accepted=none) ∨
          (score path≤target.val^2 ∧
            let U := planeNVBRetainedPathRealization state Cg path
            ∃ (href : P.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ U.time)
              (hxU : x∈planeNVBConformingFESpace p (U.spatial ⟨0,U.time.slabCount_pos⟩)),
              let η := U.physicalMeasuredEstimator P j href p x hxU f hf
              (η≤(target.val : ℝ) ∧ accepted=some U) ∨ ((target.val : ℝ)<η ∧ accepted=none)))

end SpaceTimeOptimality.Optimality
