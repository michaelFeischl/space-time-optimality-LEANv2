/- Copyright (c) 2026. All rights reserved. -/
module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchGeometryInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMatchedEdgePatchV2Internal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2Internal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2ExhaustiveInternal
import Mathlib.Data.Set.Card

/-!
Exact leaf growth for the actual simultaneous execute patch. The supplied
uniform whole-edge incidence bound is applied to the event's own terminal.
-/

public section

open Set

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- The actual no-outgoing terminal has a patch of at most two leaves under
the source-scoped uniform whole-edge incidence bound. -/
theorem terminal_patch_card_le_two
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (s : PlaneNVBCappedSearchMemory a) (terminal : s.LiveLeaf)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next) :
    (s.mesh.val.refinementEdgeStar terminal.val).card ≤ 2 := by
  have bound := uniformPatchBound terminal.val.path.length terminal.val
    (PlaneNVBRawForestMeshV2.mem_fullGeneration_leafNodes_of_path_length a terminal.val)
  rw [← s.terminal_uniform_star terminal matched] at bound
  exact (Set.ncard_coe_finset (s.mesh.val.refinementEdgeStar terminal.val)) ▸ bound

/-- Replacing selected entries by two children adds exactly the number of
selected entries to the literal list length. -/
private theorem length_flatMap_children (l : List (PlaneNVBNode r))
    (patch : Finset (PlaneNVBNode r)) :
    (l.flatMap fun z =>
      if z ∈ patch then [z.child false, z.child true] else [z]).length =
        l.length + (l.filter fun z => decide (z ∈ patch)).length := by
  classical
  induction l with
  | nil => rfl
  | cons z rest ih =>
      by_cases selected : z ∈ patch
      · simp only [List.flatMap_cons, ite_eq_left selected, List.length_append,
          List.length_cons, List.length_nil, List.filter_cons,
          decide_eq_true selected, ite_true, ih]
        omega
      · simp only [List.flatMap_cons, ite_eq_right selected, List.length_append,
          List.length_cons, List.length_nil, List.filter_cons,
          decide_eq_false selected, Bool.false_eq_true, ite_false, ih]
        omega

/-- The simultaneous actual patch contributes exactly one additional leaf per
patch member, using the raw split rule and duplicate-free input leaves. -/
theorem leafNodes_length_split_eq
    (s u : PlaneNVBCappedSearchMemory a) (terminal : s.LiveLeaf)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val) :
    u.mesh.val.leafNodes.length = s.mesh.val.leafNodes.length +
      (s.mesh.val.refinementEdgeStar terminal.val).card := by
  classical
  let patch := s.mesh.val.refinementEdgeStar terminal.val
  have selected :
      (s.mesh.val.leafNodes.filter fun z => decide (z ∈ patch)).toFinset = patch := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun member => member.2
    · intro member
      exact ⟨((PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff
        s.mesh.val terminal.val z).mp member).1, member⟩
  have count : (s.mesh.val.leafNodes.filter fun z => decide (z ∈ patch)).length =
      patch.card := by
    rw [← List.toFinset_card_of_nodup
      (s.mesh.val.leafNodes_nodup.filter (fun z => decide (z ∈ patch))), selected]
  rw [split, PlaneNVBRawForestMeshV2.splitRefinementEdgeStar,
    PlaneNVBRawForestMeshV2.splitSelected_leafNodes, length_flatMap_children]
  exact congrArg (s.mesh.val.leafNodes.length + ·) count

/-- One execution's actual terminal patch increases the literal leaf count by
at most two. Its matching and split inputs are exactly the execute fields. -/
theorem leafNodes_length_split_le_two
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    (s u : PlaneNVBCappedSearchMemory a) (terminal : s.LiveLeaf)
    (matched : ¬ ∃ next : PlaneNVBNode r,
      PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val) :
    u.mesh.val.leafNodes.length ≤ s.mesh.val.leafNodes.length + 2 := by
  rw [s.leafNodes_length_split_eq u terminal split]
  exact Nat.add_le_add_left (terminal_patch_card_le_two uniformPatchBound s terminal matched) _

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchMemory
