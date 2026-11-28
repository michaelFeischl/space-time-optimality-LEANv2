module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLeafGrowthInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import Lean.Elab.Tactic.Omega

/-! The physical leaf count of every initialized planar search memory is
bounded by twice its stored patch cost, including all legal resumptions. -/

public section

open Set

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (uniformPatchBound : ∀ (g : ℕ) (uniformNode : PlaneNVBNode r),
      uniformNode ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes →
      ({other : PlaneNVBNode r |
        other ∈ (PlaneNVBRawForestMeshV2.fullGeneration a g).leafNodes ∧
          segment ℝ ((a.nodeTriangle uniformNode).triangle.points 0)
              ((a.nodeTriangle uniformNode).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior}).ncard ≤ 2)
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}

include uniformPatchBound in
private theorem initialized_leaf_count_bound
    (initialBudget : {b : ℕ // 0 < b}) {last : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last) :
    match last.stage with
    | .ready | .skipped => True
    | .running s | .marked s _ | .capped s _ | .retained s =>
        s.mesh.val.leafNodes.length ≤ 2 * s.cost := by
  induction history with
  | refl => trivial
  | @tail before after history edge ih =>
      obtain ⟨action, event⟩ := edge
      cases event with
      | «initialize» B fits =>
          change floor.val.leafNodes.length ≤ 2 * floor.val.cells.toFinset.card
          rw [floor.physical_cells_card_eq_leafNodes_length]
          omega
      | skip B tooLarge => trivial
      | select B s mark positive active maximal => exact ih
      | cap B s mark tooLarge => exact ih
      | execute B s u mark terminal fits descent matched split penalties cost =>
          have growth := s.leafNodes_length_split_le_two uniformPatchBound u terminal matched split
          change s.mesh.val.leafNodes.length ≤ 2 * s.cost at ih
          change u.mesh.val.leafNodes.length ≤ 2 * u.cost
          omega
      | retain B s stopped => exact ih
      | resumeSkipped B B' doubled => trivial
      | resumeCapped B B' s mark doubled fits => exact ih
      | resumeRetained B B' s doubled fits => exact ih

include uniformPatchBound in
/-- Every physical memory reached from the literal ready state satisfies the
planar patch factor, independently of maximizing ties and budget resumptions. -/
theorem physical_cells_le_two_cost_of_initialized_history
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (memory : last.stage = .running s ∨
      (∃ mark : s.LiveLeaf, last.stage = .marked s mark) ∨
      (∃ mark : s.LiveLeaf, last.stage = .capped s mark) ∨
      last.stage = .retained s) :
    s.mesh.val.cells.toFinset.card ≤ 2 * s.cost := by
  rw [s.mesh.physical_cells_card_eq_leafNodes_length]
  have bound := initialized_leaf_count_bound uniformPatchBound initialBudget history
  rcases memory with running | ⟨mark, marked⟩ | ⟨mark, capped⟩ | retained
  · rw [running] at bound
    exact bound
  · rw [marked] at bound
    exact bound
  · rw [capped] at bound
    exact bound
  · rw [retained] at bound
    exact bound

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent
