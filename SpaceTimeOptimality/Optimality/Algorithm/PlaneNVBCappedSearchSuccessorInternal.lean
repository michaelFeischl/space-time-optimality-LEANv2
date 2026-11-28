module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchGeometryInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMatchedEdgePatchV2ConformityInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2Internal
import Mathlib.Data.List.Pairwise

/-!
# Actual execute successors at a prescribed planar terminal

The whole simultaneous output receives its own parent's updated penalty.
Parent choice is local to the existence proof; disjoint output blocks make
its value independent of that choice. The mark and terminal are never changed.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

private theorem flatMap_parent_unique {α γ : Type*} (l : List α) (b : α → List γ)
    (nd : (l.flatMap b).Nodup) {p q : α} {n : γ}
    (hp : p ∈ l) (hq : q ∈ l) (hnp : n ∈ b p) (hnq : n ∈ b q) : p = q := by
  by_contra different
  exact (List.nodup_flatMap.mp nd).2.forall hp hq different hnp hnq

/-- No outgoing descent forces matching at this prescribed terminal. -/
theorem terminal_refinementEdgeStar_matches (s : PlaneNVBCappedSearchMemory a)
    (terminal : s.LiveLeaf)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next) :
    ∀ parent ∈ s.mesh.val.refinementEdgeStar terminal.val,
      ({(a.nodeTriangle parent).triangle.points 0,
          (a.nodeTriangle parent).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle terminal.val).triangle.points 0,
          (a.nodeTriangle terminal.val).triangle.points 2} : Set NVBPlane) := by
  intro parent member
  obtain ⟨live, incident⟩ :=
    (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff _ _ _).mp member
  by_contra mismatch
  by_cases same : terminal.val = parent
  · subst parent
    exact mismatch rfl
  · exact matched ⟨parent, terminal.property, live, same, incident, mismatch⟩

/-- A full-star successor exists and every output has the updated value of
any of its actual parent representations. This includes both children of
all split parents and every survivor, with arbitrary nonnegative weights. -/
theorem exists_successor_memory_of_terminal (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (mark terminal : s.LiveLeaf)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next) :
    ∃ u : PlaneNVBCappedSearchMemory a,
      u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val ∧
      s.inherits_penalties u w mark terminal ∧
      u.cost = s.cost + 1 ∧
      ∀ (old : s.LiveLeaf) (n : u.LiveLeaf),
        ((old.val ∉ s.mesh.val.refinementEdgeStar terminal.val ∧ n.val = old.val) ∨
          (old.val ∈ s.mesh.val.refinementEdgeStar terminal.val ∧
            ∃ side : Bool, n.val = old.val.child side)) →
        u.penalty n = s.markedPenalty w mark old := by
  classical
  let mesh : PlaneNVBMeshV2 Ω r a :=
    ⟨s.mesh.val.splitRefinementEdgeStar terminal.val,
      PlaneNVBRawForestMeshV2.splitRefinementEdgeStar_isConforming_of_matched
        s.mesh.val s.mesh.property terminal.val
        (s.terminal_refinementEdgeStar_matches terminal matched)⟩
  let block (parent : PlaneNVBNode r) : List (PlaneNVBNode r) :=
    if parent ∈ s.mesh.val.refinementEdgeStar terminal.val
    then [parent.child false, parent.child true] else [parent]
  have output : mesh.val.leafNodes = s.mesh.val.leafNodes.flatMap block := by
    exact s.mesh.val.splitSelected_leafNodes (s.mesh.val.refinementEdgeStar terminal.val)
  have nodup : (s.mesh.val.leafNodes.flatMap block).Nodup :=
    output ▸ mesh.val.leafNodes_nodup
  have covered (n : {node : PlaneNVBNode r // node ∈ mesh.val.leafNodes}) :
      ∃ old : s.LiveLeaf, n.val ∈ block old.val := by
    have liveOutput : n.val ∈ s.mesh.val.leafNodes.flatMap block := by
      rw [← output]
      exact n.property
    obtain ⟨parent, live, member⟩ := List.mem_flatMap.mp liveOutput
    exact ⟨⟨parent, live⟩, member⟩
  let parent (n : {node : PlaneNVBNode r // node ∈ mesh.val.leafNodes}) : s.LiveLeaf :=
    Classical.choose (covered n)
  have belongs (n : {node : PlaneNVBNode r // node ∈ mesh.val.leafNodes}) :
      n.val ∈ block (parent n).val := Classical.choose_spec (covered n)
  let u : PlaneNVBCappedSearchMemory a :=
    ⟨mesh, fun n => s.markedPenalty w mark (parent n), s.cost + 1⟩
  have own (old : s.LiveLeaf) (n : u.LiveLeaf) (member : n.val ∈ block old.val) :
      u.penalty n = s.markedPenalty w mark old := by
    have same : parent n = old := Subtype.ext
      (flatMap_parent_unique _ block nodup (parent n).property old.property
        (belongs n) member)
    exact congrArg (s.markedPenalty w mark) same
  have inherited : s.inherits_penalties u w mark terminal := by
    intro n
    have member := belongs n
    have value := own (parent n) n member
    by_cases selected : (parent n).val ∈ s.mesh.val.refinementEdgeStar terminal.val
    · have child : n.val = (parent n).val.child false ∨
          n.val = (parent n).val.child true := by
        simpa only [block, ite_eq_left selected, List.mem_cons, List.not_mem_nil, or_false] using member
      rcases child with left | right
      · exact Or.inr ⟨parent n, selected, false, left, value⟩
      · exact Or.inr ⟨parent n, selected, true, right, value⟩
    · have survivor : n.val = (parent n).val := by
        simpa only [block, ite_eq_right selected, List.mem_singleton] using member
      exact Or.inl ⟨parent n, selected, survivor, value⟩
  refine ⟨u, rfl, inherited, rfl, ?_⟩
  intro old n representation
  apply own old n
  rcases representation with ⟨notSelected, survivor⟩ | ⟨selected, side, child⟩
  · simpa only [block, ite_eq_right notSelected, List.mem_singleton] using survivor
  · dsimp only [block]
    rw [ite_eq_left selected, child]
    cases side <;> simp only [List.mem_cons, true_or, or_true]

end PlaneNVBCappedSearchMemory

namespace PlaneNVBCappedSearchEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- The prescribed-terminal event also carries the source's necessary-patch
conclusion for every conforming comparison target in the same forest. -/
theorem exists_execute_of_terminal_with_necessity
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (B : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) (mark terminal : s.LiveLeaf)
    (fits : s.cost + 1 ≤ B.val)
    (descent : Relation.ReflTransGen
      (PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val) mark.val terminal.val)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next) :
    ∃ u : PlaneNVBCappedSearchMemory a,
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked s mark⟩
        (.execute mark.val terminal.val) ⟨B, .running u⟩ ∧
      ∀ S : PlaneNVBMeshV2 Ω r a,
        PlaneNVBTree.isInternalAt (S.val.refinement mark.val.root) mark.val.path →
        ∀ other ∈ s.mesh.val.refinementEdgeStar terminal.val,
          PlaneNVBTree.isInternalAt (S.val.refinement other.root) other.path := by
  obtain ⟨u, split, penalties, cost, _⟩ :=
    s.exists_successor_memory_of_terminal w mark terminal matched
  refine ⟨u, .execute B s u mark terminal fits descent matched split penalties cost, ?_⟩
  intro S internal
  exact s.terminal_patch_internal_of_mark_internal S mark terminal descent internal

/-- Execute at any prescribed reached no-outgoing terminal whose next unit
cost fits. No positivity, scheduler or successor-memory premise is needed. -/
theorem exists_execute_of_terminal
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (B : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) (mark terminal : s.LiveLeaf)
    (fits : s.cost + 1 ≤ B.val)
    (descent : Relation.ReflTransGen
      (PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val) mark.val terminal.val)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next) :
    ∃ u : PlaneNVBCappedSearchMemory a,
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked s mark⟩
        (.execute mark.val terminal.val) ⟨B, .running u⟩ := by
  obtain ⟨u, event, _⟩ := exists_execute_of_terminal_with_necessity
    floor w target B s mark terminal fits descent matched
  exact ⟨u, event⟩

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality
