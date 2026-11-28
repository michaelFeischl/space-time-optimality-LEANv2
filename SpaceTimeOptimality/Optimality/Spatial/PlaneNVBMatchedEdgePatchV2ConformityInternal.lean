module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMatchedEdgePatchV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2BoundaryAllInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2DescentInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2

/-!
# Physical conformity of a simultaneous matched V2 refinement-edge patch
-/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

private theorem physicalPair_symm {t u : TwoDimNVBTriangle}
    (h : t.triangle.closedInterior ≠ u.triangle.closedInterior ∧
      t.triangle.closedInterior ∩ u.triangle.closedInterior =
        convexHull ℝ (Set.range t.triangle.points ∩ Set.range u.triangle.points)) :
    u.triangle.closedInterior ≠ t.triangle.closedInterior ∧
      u.triangle.closedInterior ∩ t.triangle.closedInterior =
        convexHull ℝ (Set.range u.triangle.points ∩ Set.range t.triangle.points) := by
  obtain ⟨hne, hface⟩ := h
  constructor
  · exact Ne.symm hne
  · rw [Set.inter_comm u.triangle.closedInterior t.triangle.closedInterior,
      hface, Set.inter_comm (Set.range u.triangle.points)
        (Set.range t.triangle.points)]

namespace PlaneNVBRawForestMeshV2

private theorem mem_splitRefinementEdgeStar_cases
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (marked output : PlaneNVBNode r)
    (hout : output ∈ (M.splitRefinementEdgeStar marked).leafNodes) :
    ∃ parent ∈ M.leafNodes,
      (parent ∈ M.refinementEdgeStar marked ∧
        ∃ side : Bool, output = parent.child side) ∨
      (parent ∉ M.refinementEdgeStar marked ∧ output = parent) := by
  rw [splitRefinementEdgeStar, splitSelected_leafNodes] at hout
  obtain ⟨parent, hp, hresult⟩ := List.mem_flatMap.mp hout
  by_cases hsel : parent ∈ M.refinementEdgeStar marked
  · simp [hsel] at hresult
    rcases hresult with hfalse | htrue
    · exact ⟨parent, hp, Or.inl ⟨hsel, false, hfalse⟩⟩
    · exact ⟨parent, hp, Or.inl ⟨hsel, true, htrue⟩⟩
  · simp [hsel] at hresult
    exact ⟨parent, hp, Or.inr ⟨hsel, hresult⟩⟩

/-- Splitting exactly a matched current refinement-edge star preserves the
full V2 physical face-to-face conformity predicate. The matching condition
here is discharged by the terminal descent theorem below; it is not a new
mesh-family assumption. -/
theorem splitRefinementEdgeStar_isConforming_of_matched
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (marked : PlaneNVBNode r)
    (hmatched : ∀ parent ∈ M.refinementEdgeStar marked,
      ({(a.nodeTriangle parent).triangle.points 0,
          (a.nodeTriangle parent).triangle.points 2} : Set NVBPlane) =
        ({(a.nodeTriangle marked).triangle.points 0,
          (a.nodeTriangle marked).triangle.points 2} : Set NVBPlane)) :
    (M.splitRefinementEdgeStar marked).IsConforming := by
  intro output houtput otherOutput hotherOutput hne
  obtain ⟨parent, hp, hpCase⟩ :=
    mem_splitRefinementEdgeStar_cases M marked output houtput
  obtain ⟨otherParent, hq, hqCase⟩ :=
    mem_splitRefinementEdgeStar_cases M marked otherOutput hotherOutput
  rcases hpCase with ⟨hpSel, side, houtEq⟩ | ⟨hpNot, houtEq⟩
  · subst output
    rcases hqCase with ⟨hqSel, otherSide, hotherEq⟩ | ⟨hqNot, hotherEq⟩
    · subst otherOutput
      rw [a.nodeTriangle_child, a.nodeTriangle_child]
      by_cases hpq : parent = otherParent
      · subst otherParent
        have hsides : side ≠ otherSide := by
          intro hside
          subst otherSide
          exact hne rfl
        cases side <;> cases otherSide
        · exact (hsides rfl).elim
        · simpa [TwoDimNVBTriangle.selectedChild] using
            (a.nodeTriangle parent).first_children_are_conforming_v2
        · exact physicalPair_symm (by
            simpa [TwoDimNVBTriangle.selectedChild] using
              (a.nodeTriangle parent).first_children_are_conforming_v2)
        · exact (hsides rfl).elim
      · have hparents := hM parent hp otherParent hq hpq
        have hpair :
            ({(a.nodeTriangle parent).triangle.points 0,
                (a.nodeTriangle parent).triangle.points 2} : Set NVBPlane) =
              ({(a.nodeTriangle otherParent).triangle.points 0,
                (a.nodeTriangle otherParent).triangle.points 2} : Set NVBPlane) :=
          (hmatched parent hpSel).trans (hmatched otherParent hqSel).symm
        have hmatch :
            (Set.range (a.nodeTriangle parent).triangle.points ∩
              Set.range (a.nodeTriangle otherParent).triangle.points).ncard = 2 →
              (({(a.nodeTriangle parent).triangle.points 0,
                  (a.nodeTriangle parent).triangle.points 2} : Set NVBPlane) =
                (Set.range (a.nodeTriangle parent).triangle.points ∩
                  Set.range (a.nodeTriangle otherParent).triangle.points) ↔
               ({(a.nodeTriangle otherParent).triangle.points 0,
                  (a.nodeTriangle otherParent).triangle.points 2} : Set NVBPlane) =
                (Set.range (a.nodeTriangle parent).triangle.points ∩
                  Set.range (a.nodeTriangle otherParent).triangle.points)) := by
          intro _
          rw [hpair]
        exact (a.nodeTriangle parent).selectedChildren_conforming_of_matching_parents
          (a.nodeTriangle otherParent) hparents.1 hparents.2
          hmatch side otherSide
    · subst otherOutput
      rw [a.nodeTriangle_child]
      have hpq : parent ≠ otherParent := by
        intro heq
        subst otherParent
        exact hqNot hpSel
      have hparents := hM parent hp otherParent hq hpq
      have hnotIncident :
          ¬ segment ℝ ((a.nodeTriangle marked).triangle.points 0)
              ((a.nodeTriangle marked).triangle.points 2) ⊆
            (a.nodeTriangle otherParent).triangle.closedInterior := by
        intro hinc
        exact hqNot ((mem_refinementEdgeStar_iff M marked otherParent).mpr
          ⟨hq, hinc⟩)
      have hseg :
          segment ℝ ((a.nodeTriangle parent).triangle.points 0)
              ((a.nodeTriangle parent).triangle.points 2) =
            segment ℝ ((a.nodeTriangle marked).triangle.points 0)
              ((a.nodeTriangle marked).triangle.points 2) := by
        simpa only [convexHull_pair] using
          congrArg (convexHull ℝ) (hmatched parent hpSel)
      have hnotParent :
          ¬ segment ℝ ((a.nodeTriangle parent).triangle.points 0)
              ((a.nodeTriangle parent).triangle.points 2) ⊆
            (a.nodeTriangle otherParent).triangle.closedInterior := by
        rw [hseg]
        exact hnotIncident
      exact (a.nodeTriangle parent).selectedChild_unsplit_conforming_of_not_incident
        (a.nodeTriangle otherParent) hparents.1 hparents.2 hnotParent side
  · subst output
    rcases hqCase with ⟨hqSel, otherSide, hotherEq⟩ | ⟨hqNot, hotherEq⟩
    · subst otherOutput
      rw [a.nodeTriangle_child]
      have hqp : otherParent ≠ parent := by
        intro heq
        subst parent
        exact hpNot hqSel
      have hparents := hM otherParent hq parent hp hqp
      have hnotIncident :
          ¬ segment ℝ ((a.nodeTriangle marked).triangle.points 0)
              ((a.nodeTriangle marked).triangle.points 2) ⊆
            (a.nodeTriangle parent).triangle.closedInterior := by
        intro hinc
        exact hpNot ((mem_refinementEdgeStar_iff M marked parent).mpr
          ⟨hp, hinc⟩)
      have hseg :
          segment ℝ ((a.nodeTriangle otherParent).triangle.points 0)
              ((a.nodeTriangle otherParent).triangle.points 2) =
            segment ℝ ((a.nodeTriangle marked).triangle.points 0)
              ((a.nodeTriangle marked).triangle.points 2) := by
        simpa only [convexHull_pair] using
          congrArg (convexHull ℝ) (hmatched otherParent hqSel)
      have hnotParent :
          ¬ segment ℝ ((a.nodeTriangle otherParent).triangle.points 0)
              ((a.nodeTriangle otherParent).triangle.points 2) ⊆
            (a.nodeTriangle parent).triangle.closedInterior := by
        rw [hseg]
        exact hnotIncident
      exact physicalPair_symm
        ((a.nodeTriangle otherParent).selectedChild_unsplit_conforming_of_not_incident
          (a.nodeTriangle parent) hparents.1 hparents.2 hnotParent otherSide)
    · subst otherOutput
      exact hM parent hp otherParent hq hne

/-- Any marked leaf admits a finite, possibly preceding, matched edge-star
raw split whose output is a physically conforming corrected V2 mesh. The
terminal may differ from the original mark, as permitted by the source. -/
theorem exists_conforming_matchedEdgeStar_step
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBRawForestMeshV2 a) (hM : M.IsConforming)
    (node : PlaneNVBNode r) (hnode : node ∈ M.leafNodes) :
    ∃ terminal ∈ M.leafNodes,
      Relation.ReflTransGen (UnmatchedDescent M) node terminal ∧
        (M.splitRefinementEdgeStar terminal).IsConforming := by
  obtain ⟨terminal, hleaf, hreach, hmatched⟩ :=
    exists_terminal_matchedEdgeStar M hM node hnode
  refine ⟨terminal, hleaf, hreach, ?_⟩
  apply splitRefinementEdgeStar_isConforming_of_matched M hM terminal
  intro parent hp
  obtain ⟨hparent, hincident⟩ :=
    (mem_refinementEdgeStar_iff M terminal parent).mp hp
  exact hmatched parent hparent hincident

end PlaneNVBRawForestMeshV2

namespace PlaneNVBMeshV2

/-- The local matched edge-star step produces an actual corrected V2
conforming mesh from any current conforming mesh and marked current leaf. -/
theorem exists_matchedEdgeStar_step
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M : PlaneNVBMeshV2 Ω r a) (node : PlaneNVBNode r)
    (hnode : node ∈ M.val.leafNodes) :
    ∃ terminal ∈ M.val.leafNodes,
      Relation.ReflTransGen
          (PlaneNVBRawForestMeshV2.UnmatchedDescent M.val) node terminal ∧
        ∃ N : PlaneNVBMeshV2 Ω r a,
          N.val = M.val.splitRefinementEdgeStar terminal := by
  obtain ⟨terminal, hleaf, hreach, hconform⟩ :=
    PlaneNVBRawForestMeshV2.exists_conforming_matchedEdgeStar_step
      M.val M.property node hnode
  exact ⟨terminal, hleaf, hreach,
    ⟨⟨M.val.splitRefinementEdgeStar terminal, hconform⟩, rfl⟩⟩

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
