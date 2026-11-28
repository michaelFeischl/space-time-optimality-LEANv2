module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFixedPatchIntersectionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchInvariantV2Internal
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Incremental counting of the supplied comparator's patch steps

The counter is the finite number of supplied comparator terminals already
internal in the current mesh. Terminal witnesses are chosen from the actual
comparator steps inside the final proof; no search or comparison estimate is
stored as data.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem leaf_path_split_info
    {r : ℕ} (P : Finset (PlaneNVBNode r))
    (base : PlaneNVBNode r) (tree : BinaryTree Unit) (leaf : PlaneNVBNode r)
    (hleaf : leaf ∈ base.leafNodes tree) :
    ∃ path : List Bool,
      leaf = (⟨base.root, base.path ++ path⟩ : PlaneNVBNode r) ∧
        ¬ PlaneNVBTree.isInternalAt tree path ∧
        (leaf ∈ P → PlaneNVBTree.isInternalAt
          (PlaneNVBSelectiveSplitV2.splitSelected P base tree) path) := by
  induction tree generalizing base with
  | nil =>
      have heq : leaf = base := by simpa only [PlaneNVBNode.leafNodes,
        List.mem_singleton] using hleaf
      subst leaf
      refine ⟨[], ?_, ?_, ?_⟩
      · simp only [List.append_nil]
      · simp only [PlaneNVBTree.isInternalAt, not_false_eq_true]
      · intro hsel
        simp only [PlaneNVBSelectiveSplitV2.splitSelected, ite_eq_left hsel,
          PlaneNVBTree.isInternalAt]
  | node value left right ihLeft ihRight =>
      cases value
      rcases List.mem_append.mp hleaf with hleft | hright
      · obtain ⟨path, heq, hnot, hsel⟩ := ihLeft (base.child false) hleft
        refine ⟨false :: path, ?_, hnot, hsel⟩
        simpa only [PlaneNVBNode.child, List.append_assoc,
          List.singleton_append] using heq
      · obtain ⟨path, heq, hnot, hsel⟩ := ihRight (base.child true) hright
        refine ⟨true :: path, ?_, hnot, hsel⟩
        simpa only [PlaneNVBNode.child, List.append_assoc,
          List.singleton_append] using heq

namespace PlaneNVBRawForestMeshV2

/-- A current leaf cannot already be internal. -/
theorem not_isInternalAt_of_mem_leafNodes
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (node : PlaneNVBNode r)
    (hleaf : node ∈ M.leafNodes) :
    ¬ PlaneNVBTree.isInternalAt (M.refinement node.root) node.path := by
  obtain ⟨root, _, hroot⟩ := List.mem_flatMap.mp hleaf
  obtain ⟨path, heq, hnot, _⟩ := leaf_path_split_info ∅
    (⟨root, []⟩ : PlaneNVBNode r) (M.refinement root) node hroot
  have hr : node.root = root := congrArg PlaneNVBNode.root heq
  have hp : node.path = path := by
    simpa only [List.nil_append] using congrArg PlaneNVBNode.path heq
  simpa only [hr, hp] using hnot

/-- A selected current leaf becomes internal under simultaneous splitting. -/
theorem isInternalAt_splitSelected_of_selected_leaf
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (P : Finset (PlaneNVBNode r))
    (node : PlaneNVBNode r) (hleaf : node ∈ M.leafNodes) (hsel : node ∈ P) :
    PlaneNVBTree.isInternalAt
      ((M.splitSelected P).refinement node.root) node.path := by
  obtain ⟨root, _, hroot⟩ := List.mem_flatMap.mp hleaf
  obtain ⟨path, heq, _, hnew⟩ := leaf_path_split_info P
    (⟨root, []⟩ : PlaneNVBNode r) (M.refinement root) node hroot
  have hr : node.root = root := congrArg PlaneNVBNode.root heq
  have hp : node.path = path := by
    simpa only [List.nil_append] using congrArg PlaneNVBNode.path heq
  simpa only [splitSelected, hr, hp] using hnew hsel

/-- An edge-star split internalizes exactly its selected current leaves in
addition to preserving the old internal nodes. -/
theorem isInternalAt_splitRefinementEdgeStar_iff
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (terminal node : PlaneNVBNode r) :
    PlaneNVBTree.isInternalAt
        ((M.splitRefinementEdgeStar terminal).refinement node.root) node.path ↔
      PlaneNVBTree.isInternalAt (M.refinement node.root) node.path ∨
        node ∈ M.refinementEdgeStar terminal := by
  constructor
  · intro h
    simpa only [List.nil_append] using
      PlaneNVBSelectiveSplitV2.isInternalAt_or_selected_of_isInternalAt_splitSelected
        (M.refinementEdgeStar terminal) (⟨node.root, []⟩ : PlaneNVBNode r)
        (M.refinement node.root) node.path h
  · rintro (hold | hsel)
    · exact isInternalAt_splitSelected_of_isInternalAt M
        (M.refinementEdgeStar terminal) node hold
    · exact isInternalAt_splitSelected_of_selected_leaf M
        (M.refinementEdgeStar terminal) node
        ((mem_refinementEdgeStar_iff M terminal node).mp hsel).1 hsel

/-- Literal finite counter of the supplied comparator-step terminals that
are already internal in a current raw mesh. -/
noncomputable def usedFixedPatchSteps
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (terminal : Fin L → PlaneNVBNode r) (M : PlaneNVBRawForestMeshV2 a) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun i =>
      PlaneNVBTree.isInternalAt (M.refinement (terminal i).root) (terminal i).path).card

/-- There are only `L` supplied comparator-step indices. -/
theorem usedFixedPatchSteps_le
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (terminal : Fin L → PlaneNVBNode r) (M : PlaneNVBRawForestMeshV2 a) :
    usedFixedPatchSteps terminal M ≤ L := by
  classical
  simpa only [usedFixedPatchSteps, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin L))
      (fun i => PlaneNVBTree.isInternalAt
        (M.refinement (terminal i).root) (terminal i).path)

/-- Internal-node persistence makes the literal counter nondecreasing. -/
theorem usedFixedPatchSteps_mono
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (terminal : Fin L → PlaneNVBNode r) (M K : PlaneNVBRawForestMeshV2 a)
    (h : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (M.refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (K.refinement node.root) node.path) :
    usedFixedPatchSteps terminal M ≤ usedFixedPatchSteps terminal K := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
    h (terminal i) (Finset.mem_filter.mp hi).2⟩

/-- Every actual simultaneous edge-star split preserves the counter. -/
theorem usedFixedPatchSteps_split_mono
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (terminal : Fin L → PlaneNVBNode r) (M : PlaneNVBRawForestMeshV2 a)
    (z : PlaneNVBNode r) :
    usedFixedPatchSteps terminal M ≤
      usedFixedPatchSteps terminal (M.splitRefinementEdgeStar z) := by
  apply usedFixedPatchSteps_mono
  intro node h
  exact isInternalAt_splitSelected_of_isInternalAt M (M.refinementEdgeStar z) node h

/-- Along the supplied geometric comparator history, floor-internal nodes
remain internal. This lemma uses only its actual split equalities. -/
theorem comparator_internal_persistence
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (Γ : Fin (L + 1) → PlaneNVBMeshV2 Ω r a)
    (terminal : Fin L → PlaneNVBNode r)
    (hsplit : ∀ i : Fin L,
      (Γ i.succ).val = (Γ i.castSucc).val.splitRefinementEdgeStar (terminal i))
    (node : PlaneNVBNode r) (i : Fin (L + 1))
    (h : PlaneNVBTree.isInternalAt ((Γ 0).val.refinement node.root) node.path) :
    PlaneNVBTree.isInternalAt ((Γ i).val.refinement node.root) node.path := by
  induction i using Fin.induction with
  | zero => exact h
  | succ i ih =>
      rw [hsplit i]
      exact isInternalAt_splitSelected_of_isInternalAt (Γ i.castSucc).val
        ((Γ i.castSucc).val.refinementEdgeStar (terminal i)) node ih

/-- Every comparator terminal is still a leaf at its own step, so none was
internal in the starting floor. -/
theorem usedFixedPatchSteps_zero
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (Γ : Fin (L + 1) → PlaneNVBMeshV2 Ω r a)
    (terminal : Fin L → PlaneNVBNode r)
    (hleaf : ∀ i : Fin L, terminal i ∈ (Γ i.castSucc).val.leafNodes)
    (hsplit : ∀ i : Fin L,
      (Γ i.succ).val = (Γ i.castSucc).val.splitRefinementEdgeStar (terminal i)) :
    usedFixedPatchSteps terminal (Γ 0).val = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hinternal := comparator_internal_persistence Γ terminal hsplit
    (terminal i) i.castSucc (Finset.mem_filter.mp hi).2
  exact not_isInternalAt_of_mem_leafNodes (Γ i.castSucc).val
    (terminal i) (hleaf i) hinternal

/-- A node internal at the comparator endpoint but not at its floor belongs
to the patch of a step at which it first becomes internal. -/
theorem exists_comparator_internalization_step
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (Γ : Fin (L + 1) → PlaneNVBMeshV2 Ω r a)
    (terminal : Fin L → PlaneNVBNode r)
    (hsplit : ∀ i : Fin L,
      (Γ i.succ).val = (Γ i.castSucc).val.splitRefinementEdgeStar (terminal i))
    (node : PlaneNVBNode r)
    (hzero : ¬ PlaneNVBTree.isInternalAt ((Γ 0).val.refinement node.root) node.path)
    (hlast : PlaneNVBTree.isInternalAt
      ((Γ (Fin.last L)).val.refinement node.root) node.path) :
    ∃ i : Fin L,
      ¬ PlaneNVBTree.isInternalAt ((Γ i.castSucc).val.refinement node.root) node.path ∧
        node ∈ (Γ i.castSucc).val.refinementEdgeStar (terminal i) := by
  by_contra hnone
  have hnot : ∀ i : Fin (L + 1),
      ¬ PlaneNVBTree.isInternalAt ((Γ i).val.refinement node.root) node.path := by
    intro i
    induction i using Fin.induction with
    | zero => exact hzero
    | succ i ih =>
        intro hnew
        rw [hsplit i] at hnew
        rcases (isInternalAt_splitRefinementEdgeStar_iff
          (Γ i.castSucc).val (terminal i) node).mp hnew with hold | hselected
        · exact ih hold
        · exact hnone ⟨i, ih, hselected⟩
  exact hnot (Fin.last L) hlast

/-- A good actual search patch internalizes at least one previously unused
comparator terminal. The comparator need not refine the current search mesh.
All fixed-patch identities here come from the supplied geometric steps and
the actual chosen search terminal. -/
theorem usedFixedPatchSteps_add_one_le_of_good_patch
    {Ω : Set NVBPlane} {r L : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (Γ : Fin (L + 1) → PlaneNVBMeshV2 Ω r a)
    (terminal : Fin L → PlaneNVBNode r)
    (hleaf : ∀ i : Fin L, terminal i ∈ (Γ i.castSucc).val.leafNodes)
    (hfixed : ∀ i : Fin L,
      {other : PlaneNVBNode r |
        other ∈ (Γ i.castSucc).val.refinementEdgeStar (terminal i)} =
      {other : PlaneNVBNode r |
        other ∈ (fullGeneration a (terminal i).path.length).leafNodes ∧
          segment ℝ ((a.nodeTriangle (terminal i)).triangle.points 0)
              ((a.nodeTriangle (terminal i)).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior})
    (hsplit : ∀ i : Fin L,
      (Γ i.succ).val = (Γ i.castSucc).val.splitRefinementEdgeStar (terminal i))
    (M : PlaneNVBRawForestMeshV2 a) (z : PlaneNVBNode r)
    (hz : z ∈ M.leafNodes)
    (hMz : {other : PlaneNVBNode r | other ∈ M.refinementEdgeStar z} =
      {other : PlaneNVBNode r |
        other ∈ (fullGeneration a z.path.length).leafNodes ∧
          segment ℝ ((a.nodeTriangle z).triangle.points 0)
              ((a.nodeTriangle z).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior})
    (hfloor : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt ((Γ 0).val.refinement node.root) node.path →
        PlaneNVBTree.isInternalAt (M.refinement node.root) node.path)
    (hgood : ∀ node ∈ M.refinementEdgeStar z,
      PlaneNVBTree.isInternalAt
        ((Γ (Fin.last L)).val.refinement node.root) node.path) :
    usedFixedPatchSteps terminal M + 1 ≤
      usedFixedPatchSteps terminal (M.splitRefinementEdgeStar z) := by
  classical
  have hzpatch : z ∈ M.refinementEdgeStar z :=
    (mem_refinementEdgeStar_iff M z z).mpr
      ⟨hz, refinementEdge_subset_nodeCell a z⟩
  have hnotzero : ¬ PlaneNVBTree.isInternalAt
      ((Γ 0).val.refinement z.root) z.path := by
    intro h
    exact not_isInternalAt_of_mem_leafNodes M z hz (hfloor z h)
  obtain ⟨i, _, hzcomp⟩ := exists_comparator_internalization_step Γ terminal hsplit
    z hnotzero (hgood z hzpatch)
  have hpatches := refinementEdgeStar_eq_of_fixed_common_mem
    M (Γ i.castSucc).val z (terminal i) z hMz (hfixed i) hzpatch hzcomp
  have htcomp : terminal i ∈ (Γ i.castSucc).val.refinementEdgeStar (terminal i) :=
    (mem_refinementEdgeStar_iff (Γ i.castSucc).val (terminal i) (terminal i)).mpr
      ⟨hleaf i, refinementEdge_subset_nodeCell a (terminal i)⟩
  have htpatch : terminal i ∈ M.refinementEdgeStar z := by
    rw [hpatches]
    exact htcomp
  have hnotold : ¬ PlaneNVBTree.isInternalAt
      (M.refinement (terminal i).root) (terminal i).path :=
    not_isInternalAt_of_mem_leafNodes M (terminal i)
      ((mem_refinementEdgeStar_iff M z (terminal i)).mp htpatch).1
  have hnew : PlaneNVBTree.isInternalAt
      ((M.splitRefinementEdgeStar z).refinement (terminal i).root) (terminal i).path :=
    (isInternalAt_splitRefinementEdgeStar_iff M z (terminal i)).mpr (Or.inr htpatch)
  let before : Finset (Fin L) := Finset.univ.filter fun j =>
    PlaneNVBTree.isInternalAt (M.refinement (terminal j).root) (terminal j).path
  let after : Finset (Fin L) := Finset.univ.filter fun j =>
    PlaneNVBTree.isInternalAt
      ((M.splitRefinementEdgeStar z).refinement (terminal j).root) (terminal j).path
  have hi : i ∉ before := by
    intro h
    exact hnotold (Finset.mem_filter.mp h).2
  have hsubset : insert i before ⊆ after := by
    apply Finset.insert_subset
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnew⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        isInternalAt_splitSelected_of_isInternalAt M (M.refinementEdgeStar z)
          (terminal j) (Finset.mem_filter.mp hj).2⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem hi] at hcard
  exact hcard

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
