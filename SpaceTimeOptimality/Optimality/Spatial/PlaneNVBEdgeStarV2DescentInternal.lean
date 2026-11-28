module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2UnmatchedDescent

/-!
# Finite coarser-unmatched descent in a corrected planar V2 edge star
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

/-- Every unmatched-neighbor step strictly decreases generation, so this
descent relation is well founded on the current finite forest. -/
theorem unmatchedDescent_wellFounded
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming) :
    WellFounded (fun next current => UnmatchedDescent M current next) := by
  apply Subrelation.wf (q := fun next current => UnmatchedDescent M current next)
    (r := fun next current => next.path.length < current.path.length)
  · intro next current hstep
    exact mismatching_incident_depth_lt M hM current next
      hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hstep.2.2.2.2
  · exact InvImage.wf (fun node : PlaneNVBNode r => node.path.length) Nat.lt_wfRel.2

/-- Following coarser unmatched incident neighbors from any marked current
leaf reaches a leaf with no further unmatched incident neighbor in finitely
many steps. The reachability relation records the actual sequence of source
descent choices. -/
theorem exists_terminal_unmatchedDescent
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node : PlaneNVBNode r) (hnode : node ∈ M.leafNodes) :
    ∃ terminal ∈ M.leafNodes,
      Relation.ReflTransGen (UnmatchedDescent M) node terminal ∧
        ∀ next, ¬ UnmatchedDescent M terminal next := by
  have hWF := unmatchedDescent_wellFounded M hM
  induction node using hWF.induction with
  | h current ih =>
      by_cases hterminal : ∀ next, ¬ UnmatchedDescent M current next
      · exact ⟨current, hnode, Relation.ReflTransGen.refl, hterminal⟩
      · push Not at hterminal
        obtain ⟨next, hstep⟩ := hterminal
        obtain ⟨terminal, hleaf, hreach, hterm⟩ := ih next hstep hstep.2.1
        exact ⟨terminal, hleaf,
          (Relation.ReflTransGen.single hstep).trans hreach, hterm⟩

/-- Every marked current V2 leaf reaches, by a finite chain of strictly
coarser unmatched neighbors, a current leaf whose entire physical edge star
has matching refinement-edge endpoints. -/
theorem exists_terminal_matchedEdgeStar
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node : PlaneNVBNode r) (hnode : node ∈ M.leafNodes) :
    ∃ terminal ∈ M.leafNodes,
      Relation.ReflTransGen (UnmatchedDescent M) node terminal ∧
        ∀ other ∈ M.leafNodes,
          segment ℝ ((a.nodeTriangle terminal).triangle.points 0)
              ((a.nodeTriangle terminal).triangle.points 2) ⊆
            (a.nodeTriangle other).triangle.closedInterior →
          ({(a.nodeTriangle other).triangle.points 0,
              (a.nodeTriangle other).triangle.points 2} : Set NVBPlane) =
            ({(a.nodeTriangle terminal).triangle.points 0,
              (a.nodeTriangle terminal).triangle.points 2} : Set NVBPlane) := by
  obtain ⟨terminal, hleaf, hreach, hstop⟩ :=
    exists_terminal_unmatchedDescent M hM node hnode
  refine ⟨terminal, hleaf, hreach, ?_⟩
  intro other hother hincident
  by_contra hmismatch
  by_cases heq : terminal = other
  · subst other
    exact hmismatch rfl
  · exact hstop other ⟨hleaf, hother, heq, hincident, hmismatch⟩

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
