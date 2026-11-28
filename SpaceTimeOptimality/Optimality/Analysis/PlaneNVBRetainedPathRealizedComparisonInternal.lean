module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBRetainedPathRealization
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchHistoryInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogContinuationInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchGeometryInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRealizedComparisonInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffsetPropertiesInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingSiblingCompletenessInternal

/-! Physical admissibility and floor provenance of every retained candidate. -/
public section
open Set TopologicalSpace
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

private theorem memory_floor {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal) (τ : {c : NNReal // 0<c})
    (b₀ b : {m : ℕ // 0<m}) (m : PlaneNVBCappedSearchMemory a)
    (h : Relation.ReflTransGen (fun u v : PlaneNVBCappedSearchState a => ∃ e,
      PlaneNVBCappedSearchEvent floor w τ u e v) ⟨b₀,.ready⟩ ⟨b,.retained m⟩) :
    Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep floor m.mesh := by
  apply PlaneNVBCappedSearchEvent.memory_invariant_of_history (floor:=floor) (w:=w) (target:=τ)
    (fun s => Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep floor s.mesh) 0 .refl
    _ b₀ ⟨b,.retained m⟩ m h (Or.inr (Or.inr (Or.inr rfl))) zero_le
  intro B s u mark terminal event hs _ _
  generalize he : PlaneNVBCappedSearchAction.execute mark.val terminal.val = label at event
  cases event with
  | execute _ _ _ _ term _ _ matched split _ _ =>
    exact hs.tail ⟨term.val,term.property,s.terminal_uniform_star term matched,split⟩

private theorem base_floor {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) (gStar : ℕ)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (s : {x : ℝ // 0<x}) :
    Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (PlaneNVBMeshV2.fullGeneration a gStar)
      (a.slabFloorInternal gStar Cg Cr s) := by
  have ht (g : ℕ) : (PlaneNVBUniformTree.fullTree g).height=g := by
    induction g with
    | zero => rfl
    | succ g ih => simp [PlaneNVBUniformTree.fullTree_succ_eq_node,BinaryTree.height,ih]
  apply PlaneNVBMeshV2.fixedPatchReachable_fullGeneration_of_height_internal
  intro i
  change (PlaneNVBUniformTree.fullTree gStar).height≤gStar+_
  rw [ht]
  omega

/-- The actual retained memories refine their canonical floors. Their prescribed
neighbor overlay is reachable and admissible, and the first core contains all
original initial finite-element data. This holds along arbitrary legal resumes. -/
theorem planeNVBRetainedPath_realizedComparison_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (F : TimePartition T) (k : {q : ℕ // 2≤q}) {C : Finset (ℝ × ℝ)}
    (hC : TimePartition.IsTimeForestCatalog k P.time F C) (gStar : ℕ)
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (w : {q : ℝ × ℝ // q∈C} → PlaneNVBNode r → NNReal) (target : {t : NNReal // 0<t})
    (initialBudget budget : {b : ℕ // 0<b}) (start state : PlaneNVBCappedSearchCatalogState a C) :
    let floor := fun I : {q : ℝ × ℝ // q∈C} => a.slabFloor gStar Cg Cr
      ⟨I.val.2-I.val.1,sub_pos.mpr (hC.node_left_lt_right_internal I.val I.property)⟩
    (∀ node,Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchState a =>
      ∃ label,PlaneNVBCappedSearchEvent (floor node) (w node) target b label e)
      ⟨initialBudget,.ready⟩ ⟨budget,start.stages node⟩) →
    Relation.ReflTransGen (fun b e : PlaneNVBCappedSearchCatalogState a C =>
      ∃ label,PlaneNVBCappedSearchCatalogEvent C floor w target budget b label e) start state →
    ∀ path : TimePartition.retainedTilings (tEnd:=T) state.retainedIntervalsInternal Cg,
    let node := fun i : Fin path.val.slabCount => (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
      state.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C})
    let mem := fun i => (state.retainedMemoryOption (node i)).get
      (state.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))
    let S : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T := ⟨path.val,fun i => (mem i).mesh⟩
    P.time.IsEqualMSectionRefinement k path.val ∧
    (∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
      (a.slabFloorInternal gStar Cg Cr ⟨S.time.slabLength i,S.time.slabLength_pos i⟩) (S.spatial i)) ∧
    planeNVBRetainedPathRealization state Cg path=S.neighborOverlayInternal ∧
    (∃ U : P.ComparisonMeshInternal k Cg Cr,U.val=planeNVBRetainedPathRealization state Cg path) ∧
    ∀ p : {q : ℕ // 1≤q},planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩) ⊆
      planeNVBConformingFESpace p (S.spatial ⟨0,S.time.slabCount_pos⟩) := by
  intro floor init hist path node mem S
  have ht := hC.selected_tiling_isEqualMSectionRefinement_internal path.val (fun i => (node i).property)
  have hf (i : Fin path.val.slabCount) : Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
      (a.slabFloorInternal gStar Cg Cr ⟨S.time.slabLength i,S.time.slabLength_pos i⟩) (S.spatial i) := by
    have projected := PlaneNVBCappedSearchCatalogEvent.projected_local_history_from_start_internal
      C floor w target budget start state hist (node i)
    have history := (init (node i)).trans (Relation.ReflTransGen.mono (fun _ _ e => e.2) _ _ projected)
    have held : state.stages (node i)=.retained (mem i) :=
      (state.retainedMemoryOption_eq_some_iff_internal (node i) (mem i)).mp (Option.some_get _).symm
    rw [held] at history
    have reaches := memory_floor (floor (node i)) (w (node i)) target initialBudget budget (mem i) history
    have eq : floor (node i)=a.slabFloorInternal gStar Cg Cr ⟨S.time.slabLength i,S.time.slabLength_pos i⟩ := by
      unfold floor PlaneNVBInitialV2.slabFloor PlaneNVBInitialV2.slabFloorInternal
      dsimp only
      rw [a.uniformFloorOffset_eq_legacy_internal]
      rfl
    exact eq ▸ reaches
  have eq : planeNVBRetainedPathRealization state Cg path=S.neighborOverlayInternal := by
    unfold planeNVBRetainedPathRealization PlaneNVBSpaceTimeMeshV2.neighborOverlayInternal
    dsimp only [S]
    congr 1
    funext i
    dsimp only [mem,node]
    rw [previous_index_eq,next_index_eq]
  obtain ⟨U,hU,_⟩ := P.exists_realizedComparison_internal S k Cg Cr gStar S.prismCount base ht path.property.1 hf le_rfl
  refine ⟨ht,hf,eq,⟨U,hU.trans eq.symm⟩,?_⟩
  intro p
  let ii : Fin S.time.slabCount := ⟨0,S.time.slabCount_pos⟩
  apply PlaneNVBMeshV2.feSpace_subset_of_history_internal
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
  exact ((base ⟨0,P.time.slabCount_pos⟩).trans (base_floor a gStar Cg Cr ⟨S.time.slabLength ii,S.time.slabLength_pos ii⟩)).trans (hf ii)

end SpaceTimeOptimality.Optimality
