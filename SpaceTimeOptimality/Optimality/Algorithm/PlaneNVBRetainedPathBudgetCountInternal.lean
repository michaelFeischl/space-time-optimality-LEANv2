module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathPhysicalCountInternal

/-! Physical prism count of any retained path passing the actual score test. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Every path submitted to a solve has at most six times the current budget
in planar prisms, including candidates later rejected by the measured test. -/
theorem planeNVBRetainedPath_physicalCount_of_score_test_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    {T : {t : ℝ // 0 < t}}
    (P : TimePartition T) (F : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1 ≤ q})
    (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (F.spatial ⟨0, F.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hload : HeatModelLoadHasInitialH1 ⟨2, Nat.zero_lt_succ 1⟩ Ω T P f)
    (C : {C : Finset (ℝ × ℝ) //
      TimePartition.IsTimeForestCatalog ⟨j + 2, Nat.le_add_left 2 j⟩ P F.time C})
    (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (target : {t : NNReal // 0 < t})
    (initialBudget budget : {b : ℕ // 0 < b})
    (start state : PlaneNVBCappedSearchCatalogState a C.val) :
    let floor := fun I : {q : ℝ × ℝ // q ∈ C.val} =>
      a.slabFloor gStar Cg Cr
        ⟨I.val.2 - I.val.1,
          sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩
    let w := planeNVBCatalogSearchCellTruncatedPriceInternal P F.time F.spatial j p x hx f C
    (∀ node : {q : ℝ × ℝ // q ∈ C.val},
      Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action, PlaneNVBCappedSearchEvent (floor node) (w node) target before action after)
        ⟨initialBudget, .ready⟩ ⟨budget, start.stages node⟩) →
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchCatalogState a C.val =>
        ∃ label : {q : ℝ × ℝ // q ∈ C.val} × Option (PlaneNVBCappedSearchAction r),
          PlaneNVBCappedSearchCatalogEvent C.val floor w target budget before label after)
      start state →
    let β : {b : NNReal // 0 < b} :=
      ⟨(⟨budget, .ready⟩ : PlaneNVBCappedSearchState a).price target,
        (⟨budget, .ready⟩ : PlaneNVBCappedSearchState a).price_pos target⟩
    ∀ path : TimePartition.retainedTilings (tEnd := T) state.retainedIntervalsInternal Cg,
      planeNVBPhysicalRetainedPathScore P F j p x hx f hload C state Cg β path ≤ target.val^2 →
      (planeNVBRetainedPathRealization state Cg path).prismCount ≤ 6*budget.val := by
  intro floor w histories history β path passed
  let count := (planeNVBRetainedPathRealization state Cg path).prismCount
  have hβ : β.val*(budget.val : NNReal)=target.val^2 :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr budget.property.ne')
  have paid := planeNVBRetainedPath_physicalCount_le_score_internal uniformPatchBound
    P F j p x hx f hload C gStar Cg Cr target initialBudget budget start state histories history path
  have scaled : β.val * (count : NNReal) ≤ β.val * (6 * (budget.val : NNReal)) := calc
    _ ≤ (3*2 : NNReal) * planeNVBPhysicalRetainedPathScore P F j p x hx f hload C state Cg β path := paid
    _ ≤ (3*2 : NNReal) * target.val^2 := mul_le_mul_of_nonneg_left passed zero_le
    _ = _ := by rw [←hβ]; norm_num; ac_rfl
  exact_mod_cast (le_of_mul_le_mul_left scaled β.property)

end SpaceTimeOptimality.Optimality
