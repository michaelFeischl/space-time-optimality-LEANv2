module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathRealization
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalRetainedPathScore
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogContinuationInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchPhysicalCountInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchHistoryInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayInternal

/-! Physical size of every retained path at the current budget price. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem previous_index_eq {n : ℕ} (i : Fin n) :
    (if 0 < i.val then
      (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) else i) =
      overlayPrevIndex i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [overlayPrevIndex]
      · simp only [Fin.val_succ, Nat.add_sub_cancel, overlayPrevIndex, Fin.cases_succ]
        apply Fin.ext
        rfl

private theorem next_index_eq {n : ℕ} (i : Fin n) :
    (if h : i.val + 1 < n then (⟨i.val + 1, h⟩ : Fin n) else i) =
      overlayNextIndex i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [overlayNextIndex]
      · simp only [Fin.val_castSucc, Nat.add_lt_add_iff_right, j.isLt, ↓reduceDIte, overlayNextIndex, Fin.lastCases_castSucc]
        apply Fin.ext
        rfl

private theorem retainedPath_overlay_count
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {T : {t : ℝ // 0 < t}} {catalog : Finset (ℝ × ℝ)}
    (state : PlaneNVBCappedSearchCatalogState a catalog)
    (Cg : {c : ℝ // 1 ≤ c})
    (path : TimePartition.retainedTilings (tEnd := T) state.retainedIntervalsInternal Cg) :
    let node (i : Fin path.val.slabCount) : {q : ℝ × ℝ // q ∈ catalog} :=
      ⟨(path.val.cut i.castSucc, path.val.cut i.succ),
        state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩
    let memory (i : Fin path.val.slabCount) :=
      (state.retainedMemoryOption (node i)).get
        (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
    (planeNVBRetainedPathRealization state Cg path).prismCount ≤
      3 * ∑ i, (memory i).mesh.val.cells.toFinset.card := by
  intro node memory
  let M : PlaneNVBSpaceTimeMeshV2 Ω r a T := ⟨path.val, fun i => (memory i).mesh⟩
  have realization : planeNVBRetainedPathRealization state Cg path =
      M.neighborOverlayInternal := by
    unfold planeNVBRetainedPathRealization PlaneNVBSpaceTimeMeshV2.neighborOverlayInternal
    dsimp only [M]
    congr 1
    funext i
    dsimp only [M, node, memory]
    rw [previous_index_eq, next_index_eq]
  rw [realization]
  simpa only [PlaneNVBSpaceTimeMeshV2.prismCount, M, ← Fin.sum_univ_def] using
    M.neighborOverlay_prismCount_bounds_internal.2

/-- Every retained path of an actual initialized catalog continuation has
physical size bounded by six times its literal score divided by the current
price. Initialized prefixes may include any legal doubled-budget resumptions. -/
theorem planeNVBRetainedPath_physicalCount_le_score_internal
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
      β.val * ((planeNVBRetainedPathRealization state Cg path).prismCount : NNReal) ≤
        (3 * 2 : NNReal) * planeNVBPhysicalRetainedPathScore P F j p x hx f hload C state Cg β path := by
  classical
  intro floor w histories history β path
  let node (i : Fin path.val.slabCount) : {q : ℝ × ℝ // q ∈ C.val} :=
    ⟨(path.val.cut i.castSucc, path.val.cut i.succ),
      state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩
  let memory (i : Fin path.val.slabCount) :=
    (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
  have physical (i : Fin path.val.slabCount) :
      (memory i).mesh.val.cells.toFinset.card ≤ 2 * (memory i).cost := by
    have projected := PlaneNVBCappedSearchCatalogEvent.projected_local_history_from_start_internal
      C.val floor w target budget start state history (node i)
    have initialized : Relation.ReflTransGen
        (fun before after : PlaneNVBCappedSearchState a =>
          ∃ action, PlaneNVBCappedSearchEvent (floor (node i)) (w (node i)) target
            before action after)
        ⟨initialBudget, .ready⟩ ⟨budget, state.stages (node i)⟩ :=
      (histories (node i)).trans
        (Relation.ReflTransGen.mono (fun _ _ event => event.2) _ _ projected)
    have retained : state.stages (node i) = .retained (memory i) :=
      (state.retainedMemoryOption_eq_some_iff_internal (node i) (memory i)).mp
        (Option.some_get _).symm
    exact PlaneNVBCappedSearchEvent.physical_cells_le_two_cost_of_initialized_history
      uniformPatchBound initialBudget ⟨budget, state.stages (node i)⟩ (memory i)
        initialized (Or.inr (Or.inr (Or.inr retained)))
  have count : (planeNVBRetainedPathRealization state Cg path).prismCount ≤
      6 * ∑ i, (memory i).cost := by
    calc
      _ ≤ 3 * ∑ i, (memory i).mesh.val.cells.toFinset.card :=
        retainedPath_overlay_count state Cg path
      _ ≤ 3 * ∑ i, 2 * (memory i).cost :=
        Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun i _ => physical i)
      _ = _ := by rw [← Finset.mul_sum]; omega
  have price_le : β.val * (∑ i, (memory i).cost : ℕ) ≤
      planeNVBPhysicalRetainedPathScore P F j p x hx f hload C state Cg β path := by
    calc
      _ = ∑ i, β.val * ((memory i).cost : NNReal) := by
        rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ ∑ i, ((memory i).leafSum (w (node i)) + β.val * ((memory i).cost : NNReal)) :=
        Finset.sum_le_sum fun i _ => le_add_of_nonneg_left zero_le
      _ ≤ _ := by
        change _ ≤ _ + (∑ i, ((memory i).leafSum (w (node i)) +
          β.val * ((memory i).cost : NNReal)))
        exact le_add_of_nonneg_left zero_le
  have cast_count : ((planeNVBRetainedPathRealization state Cg path).prismCount : NNReal) ≤
      6 * (∑ i, (memory i).cost : ℕ) := by exact_mod_cast count
  calc
    _ ≤ β.val * (6 * (∑ i, (memory i).cost : ℕ)) := mul_le_mul_right cast_count β.val
    _ = 6 * (β.val * (∑ i, (memory i).cost : ℕ)) := by ring
    _ ≤ (3 * 2 : NNReal) * _ := by
      norm_num only [show (3 * 2 : NNReal) = 6 from by norm_num]
      exact mul_le_mul_right price_le 6

end SpaceTimeOptimality.Optimality
