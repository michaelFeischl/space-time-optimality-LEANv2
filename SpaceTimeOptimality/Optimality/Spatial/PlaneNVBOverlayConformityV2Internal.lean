module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayRawHistoryV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetCompatiblePatchStepV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchInvariantV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchStrictProgressV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestLeafCountOrderV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestTargetFrontierV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2MeshInternal

/-!
# Physical conformity of corrected V2 raw history overlays

The induction below uses only executable local patch steps. It does not apply
all-target reachability to a raw candidate whose conformity is being proved.
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

private theorem raw_isConforming_of_patch_extension
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (O : PlaneNVBRawForestMeshV2 a)
    (hstep : ∀ (K : PlaneNVBMeshV2 Ω r a) (node : PlaneNVBNode r),
      node ∈ K.val.leafNodes →
      PlaneNVBTree.isInternalAt (O.refinement node.root) node.path →
      ∃ terminal ∈ K.val.leafNodes,
        (∀ other ∈ K.val.refinementEdgeStar terminal,
          PlaneNVBTree.isInternalAt (O.refinement other.root) other.path) ∧
        ∃ L : PlaneNVBMeshV2 Ω r a,
          L.val = K.val.splitRefinementEdgeStar terminal) :
    O.IsConforming := by
  have haux (d : ℕ) :
      ∀ K : PlaneNVBMeshV2 Ω r a,
        O.leafNodes.length - K.val.leafNodes.length = d →
        (∀ node : PlaneNVBNode r,
          PlaneNVBTree.isInternalAt (K.val.refinement node.root) node.path →
            PlaneNVBTree.isInternalAt (O.refinement node.root) node.path) →
        O.IsConforming := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
        intro K hd hsubset
        by_cases hKO : K.val = O
        · rw [← hKO]
          exact K.property
        · obtain ⟨node, hnode, hnodeO⟩ :=
            PlaneNVBRawForestMeshV2.exists_target_internal_current_leaf
              K.val O hsubset hKO
          obtain ⟨terminal, hterminal, hpatch, L, hL⟩ :=
            hstep K node hnode hnodeO
          have hsubsetL : ∀ node : PlaneNVBNode r,
              PlaneNVBTree.isInternalAt (L.val.refinement node.root) node.path →
                PlaneNVBTree.isInternalAt (O.refinement node.root) node.path := by
            intro node hnodeL
            have hnodeSplit : PlaneNVBTree.isInternalAt
                ((K.val.splitRefinementEdgeStar terminal).refinement node.root)
                  node.path := by simpa [hL] using hnodeL
            exact (PlaneNVBRawForestMeshV2.splitRefinementEdgeStar_internal_subset_target
              K.val O terminal hsubset hpatch) node hnodeSplit
          have hstrict : K.val.leafNodes.length < L.val.leafNodes.length := by
            simpa [hL] using
              PlaneNVBRawForestMeshV2.leafNodes_length_lt_splitRefinementEdgeStar
                K.val terminal hterminal
          have hbound : L.val.leafNodes.length ≤ O.leafNodes.length :=
            PlaneNVBRawForestMeshV2.leafNodes_length_le_of_internal_subset
              L.val O hsubsetL
          have hdecrease : O.leafNodes.length - L.val.leafNodes.length < d := by
            omega
          exact ih (O.leafNodes.length - L.val.leafNodes.length)
            hdecrease L rfl hsubsetL
  apply haux (O.leafNodes.length - (PlaneNVBMeshV2.initial a).val.leafNodes.length)
    (PlaneNVBMeshV2.initial a) rfl
  intro node h
  simp [PlaneNVBMeshV2.initial, PlaneNVBRawForestMeshV2.initial,
    PlaneNVBTree.isInternalAt] at h

/-- Any raw history selection whose internals are the union of two physically
conforming corrected V2 histories is itself physically conforming. -/
theorem PlaneNVBRawForestMeshV2.isConforming_of_internal_union
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) (O : PlaneNVBRawForestMeshV2 a)
    (hunion : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (O.refinement node.root) node.path ↔
        PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∨
          PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path) :
    O.IsConforming := by
  apply raw_isConforming_of_patch_extension O
  intro K node hnode hnodeO
  rcases (hunion node).mp hnodeO with hM | hN
  · obtain ⟨terminal, hterminal, _hreach, _hfixed, hpatch, L, hL⟩ :=
      PlaneNVBMeshV2.exists_target_compatible_patch_step K M node hnode hM
    refine ⟨terminal, hterminal, ?_, L, hL⟩
    intro other hother
    exact (hunion other).mpr (Or.inl (hpatch other hother))
  · obtain ⟨terminal, hterminal, _hreach, _hfixed, hpatch, L, hL⟩ :=
      PlaneNVBMeshV2.exists_target_compatible_patch_step K N node hnode hN
    refine ⟨terminal, hterminal, ?_, L, hL⟩
    intro other hother
    exact (hunion other).mpr (Or.inr (hpatch other hother))

/-- Any raw history selection whose internals are the intersection of two
physically conforming corrected V2 histories is itself physically conforming. -/
theorem PlaneNVBRawForestMeshV2.isConforming_of_internal_inter
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) (O : PlaneNVBRawForestMeshV2 a)
    (hinter : ∀ node : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (O.refinement node.root) node.path ↔
        PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∧
          PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path) :
    O.IsConforming := by
  apply raw_isConforming_of_patch_extension O
  intro K node hnode hnodeO
  obtain ⟨hM, hN⟩ := (hinter node).mp hnodeO
  obtain ⟨terminal, hterminal, hreach, _hfixed, hpatchM, L, hL⟩ :=
    PlaneNVBMeshV2.exists_target_compatible_patch_step K M node hnode hM
  have hterminalN : PlaneNVBTree.isInternalAt
      (N.val.refinement terminal.root) terminal.path :=
    PlaneNVBRawForestMeshV2.internalAt_of_unmatchedDescent_reach
      K.val N.val K.property N.property node terminal hreach hN
  have hpatchN : ∀ other ∈ K.val.refinementEdgeStar terminal,
      PlaneNVBTree.isInternalAt (N.val.refinement other.root) other.path := by
    intro other hother
    by_cases heq : terminal = other
    · subst other
      exact hterminalN
    · obtain ⟨hotherLeaf, hincident⟩ :=
        (PlaneNVBRawForestMeshV2.mem_refinementEdgeStar_iff
          K.val terminal other).mp hother
      exact PlaneNVBRawForestMeshV2.incident_neighbor_internal_of_marked_internal
        K.val N.val K.property N.property terminal other
        hterminal hotherLeaf heq hincident hterminalN
  refine ⟨terminal, hterminal, ?_, L, hL⟩
  intro other hother
  exact (hinter other).mpr ⟨hpatchM other hother, hpatchN other hother⟩

/-- The union of the internal histories of two corrected V2 conforming meshes
is represented by a physically conforming common refinement. -/
theorem PlaneNVBMeshV2.exists_conforming_internal_union
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) :
    ∃ O : PlaneNVBMeshV2 Ω r a,
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (O.val.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∨
            PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path := by
  obtain ⟨O, hO⟩ := PlaneNVBRawForestMeshV2.exists_internal_union M.val N.val
  exact ⟨⟨O, PlaneNVBRawForestMeshV2.isConforming_of_internal_union M N O hO⟩, hO⟩

/-- The intersection of the internal histories of two corrected V2
conforming meshes is represented by a physically conforming common coarsening. -/
theorem PlaneNVBMeshV2.exists_conforming_internal_inter
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) :
    ∃ C : PlaneNVBMeshV2 Ω r a,
      ∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (C.val.refinement node.root) node.path ↔
          PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path ∧
            PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path := by
  obtain ⟨C, hC⟩ := PlaneNVBRawForestMeshV2.exists_internal_inter M.val N.val
  exact ⟨⟨C, PlaneNVBRawForestMeshV2.isConforming_of_internal_inter M N C hC⟩, hC⟩

end SpaceTimeOptimality.Optimality
