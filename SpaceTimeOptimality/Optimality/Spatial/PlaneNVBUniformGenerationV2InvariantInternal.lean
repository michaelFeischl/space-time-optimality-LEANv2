module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2FaceStepInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2Conformity
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2HasMatchingLeaves

/-!
# Full uniform planar V2 forest invariant

The pairwise invariant records exactly physical face-to-face conformity and
matching of refinement edges on a shared full edge. The induction splits every
current leaf simultaneously.
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

private def uniformPairCompatible (t u : TwoDimNVBTriangle) : Prop :=
  (t.triangle.closedInterior ≠ u.triangle.closedInterior ∧
    t.triangle.closedInterior ∩ u.triangle.closedInterior =
      convexHull ℝ (Set.range t.triangle.points ∩ Set.range u.triangle.points)) ∧
    ((Set.range t.triangle.points ∩ Set.range u.triangle.points).ncard = 2 →
      (({t.triangle.points 0, t.triangle.points 2} : Set NVBPlane) =
          (Set.range t.triangle.points ∩ Set.range u.triangle.points) ↔
        ({u.triangle.points 0, u.triangle.points 2} : Set NVBPlane) =
          (Set.range t.triangle.points ∩ Set.range u.triangle.points)))

private theorem uniformPairCompatible_symm {t u : TwoDimNVBTriangle}
    (h : uniformPairCompatible t u) : uniformPairCompatible u t := by
  obtain ⟨⟨hne, hface⟩, hmatch⟩ := h
  have hface' : u.triangle.closedInterior ∩ t.triangle.closedInterior =
      convexHull ℝ (Set.range u.triangle.points ∩ Set.range t.triangle.points) := by
    rw [Set.inter_comm u.triangle.closedInterior t.triangle.closedInterior,
      hface, Set.inter_comm (Set.range u.triangle.points)
        (Set.range t.triangle.points)]
  refine ⟨⟨Ne.symm hne, hface'⟩, ?_⟩
  intro hcard
  have hcard' :
      (Set.range t.triangle.points ∩ Set.range u.triangle.points).ncard = 2 := by
    simpa only [Set.inter_comm (Set.range t.triangle.points)
      (Set.range u.triangle.points)] using hcard
  simpa only [Set.inter_comm (Set.range u.triangle.points)
    (Set.range t.triangle.points)] using (hmatch hcard').symm

private theorem uniformPairCompatible_selectedChildren
    {t u : TwoDimNVBTriangle} (h : uniformPairCompatible t u)
    (side otherSide : Bool) :
    uniformPairCompatible (t.selectedChild side) (u.selectedChild otherSide) := by
  exact t.selectedChildren_compatible_of_compatible_parents u
    h.1.1 h.1.2 h.2 side otherSide

private theorem uniformPairCompatible_siblings (t : TwoDimNVBTriangle)
    {side otherSide : Bool} (hne : side ≠ otherSide) :
    uniformPairCompatible (t.selectedChild side) (t.selectedChild otherSide) := by
  cases side <;> cases otherSide
  · exact (hne rfl).elim
  · exact t.first_children_compatible
  · exact uniformPairCompatible_symm t.first_children_compatible
  · exact (hne rfl).elim

namespace PlaneNVBRawForestMeshV2

private theorem fullGeneration_pairCompatible
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (g : ℕ) :
    ∀ node ∈ (fullGeneration a g).leafNodes,
      ∀ other ∈ (fullGeneration a g).leafNodes,
        node ≠ other →
          uniformPairCompatible (a.nodeTriangle node) (a.nodeTriangle other) := by
  induction g with
  | zero =>
      intro node hnode other hother hne
      rw [fullGeneration_zero_leafNodes] at hnode hother
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnode
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hother
      have hij : i ≠ j := by
        intro heq
        subst j
        exact hne rfl
      change uniformPairCompatible (a.val i) (a.val j)
      exact ⟨⟨a.property.2.2.2.1 i j hij,
        a.property.2.2.1 i j hij⟩,
        a.property.2.2.2.2 i j hij⟩
  | succ g ih =>
      intro node hnode other hother hne
      obtain ⟨parent, hp, side, rfl⟩ :=
        (mem_fullGeneration_succ_iff a g node).mp hnode
      obtain ⟨otherParent, hq, otherSide, rfl⟩ :=
        (mem_fullGeneration_succ_iff a g other).mp hother
      rw [a.nodeTriangle_child, a.nodeTriangle_child]
      by_cases hparents : parent = otherParent
      · subst otherParent
        have hsides : side ≠ otherSide := by
          intro h
          subst otherSide
          exact hne rfl
        exact uniformPairCompatible_siblings (a.nodeTriangle parent) hsides
      · exact uniformPairCompatible_selectedChildren
          (ih parent hp otherParent hq hparents) side otherSide

/-- Every full uniform generation of the corrected V2 initial forest is
physically face-to-face conforming. -/
theorem fullGeneration_isConforming
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (g : ℕ) :
    (fullGeneration a g).IsConforming := by
  intro node hnode other hother hne
  exact (fullGeneration_pairCompatible a g node hnode other hother hne).1

/-- The matching refinement-edge invariant persists at every full uniform
generation of the corrected V2 initial forest. -/
theorem fullGeneration_hasMatchingLeaves
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r) (g : ℕ) :
    (fullGeneration a g).HasMatchingLeaves := by
  intro node hnode other hother hne hcard
  exact (fullGeneration_pairCompatible a g node hnode other hother hne).2 hcard

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
