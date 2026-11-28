module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetCompatiblePatchStepV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchInvariantV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchStrictProgressV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestLeafCountOrderV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBForestTargetFrontierV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInitialV2MeshInternal

/-!
# Every conforming corrected V2 target is reachable by fixed uniform patches
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBMeshV2

private theorem reachable_target_from_internal_subset_aux
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (N : PlaneNVBMeshV2 Ω r a) (d : ℕ) :
    ∀ M : PlaneNVBMeshV2 Ω r a,
      N.val.leafNodes.length - M.val.leafNodes.length = d →
      (∀ node : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt (M.val.refinement node.root) node.path →
          PlaneNVBTree.isInternalAt (N.val.refinement node.root) node.path) →
      Relation.ReflTransGen FixedPatchStep M N := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro M hd hsubset
      by_cases hMN : M = N
      · subst N
        exact Relation.ReflTransGen.refl
      · have hraw : M.val ≠ N.val := by
          intro h
          apply hMN
          exact Subtype.ext h
        obtain ⟨node, hnode, htargetInternal⟩ :=
          PlaneNVBRawForestMeshV2.exists_target_internal_current_leaf
            M.val N.val hsubset hraw
        obtain ⟨terminal, hterminal, hreach, hfixed,
            hpatch, K, hK⟩ :=
          exists_target_compatible_patch_step M N node hnode htargetInternal
        have hstep : FixedPatchStep M K :=
          ⟨terminal, hterminal, hfixed, hK⟩
        have hsubsetK : ∀ node : PlaneNVBNode r,
            PlaneNVBTree.isInternalAt (K.val.refinement node.root) node.path →
              PlaneNVBTree.isInternalAt
                (N.val.refinement node.root) node.path := by
          intro node hnodeK
          have hnodeSplit : PlaneNVBTree.isInternalAt
              ((M.val.splitRefinementEdgeStar terminal).refinement node.root)
                node.path := by
            simpa [hK] using hnodeK
          exact (PlaneNVBRawForestMeshV2.splitRefinementEdgeStar_internal_subset_target
            M.val N.val terminal hsubset hpatch) node hnodeSplit
        have hstrict : M.val.leafNodes.length < K.val.leafNodes.length := by
          simpa [hK] using
            PlaneNVBRawForestMeshV2.leafNodes_length_lt_splitRefinementEdgeStar
              M.val terminal hterminal
        have hbound : K.val.leafNodes.length ≤ N.val.leafNodes.length :=
          PlaneNVBRawForestMeshV2.leafNodes_length_le_of_internal_subset
            K.val N.val hsubsetK
        have hdecrease :
            N.val.leafNodes.length - K.val.leafNodes.length < d := by
          omega
        have htail := ih
          (N.val.leafNodes.length - K.val.leafNodes.length)
          hdecrease K rfl hsubsetK
        exact (Relation.ReflTransGen.single hstep).trans htail

/-- Every physically conforming corrected V2 forest target is reachable
from its unsplit roots by finitely many source-fixed uniform edge-star patch
steps. Each intermediate carrier is a physically conforming V2 mesh. -/
theorem all_conforming_targets_reachable
    {Ω : Set NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 Ω r)
    (N : PlaneNVBMeshV2 Ω r a) :
    Relation.ReflTransGen FixedPatchStep (PlaneNVBMeshV2.initial a) N := by
  apply reachable_target_from_internal_subset_aux N
    (N.val.leafNodes.length - (PlaneNVBMeshV2.initial a).val.leafNodes.length)
    (PlaneNVBMeshV2.initial a) rfl
  intro node h
  simp [PlaneNVBMeshV2.initial, PlaneNVBRawForestMeshV2.initial,
    PlaneNVBTree.isInternalAt] at h

/-- Fixed conforming patch reachability from any existing conforming forest
is equivalent to inclusion of its finite set of already split histories. -/
theorem fixedPatchReachable_iff_history_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (M N : PlaneNVBMeshV2 Ω r a) :
    Relation.ReflTransGen FixedPatchStep M N ↔
      ∀ z : PlaneNVBNode r, PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path := by
  constructor
  · intro chain
    induction chain with
    | refl => exact fun _ hz => hz
    | @tail A B _ step ih =>
      obtain ⟨leaf,_,_,hB⟩ := step
      intro z hz
      rw [hB]
      exact A.val.isInternalAt_splitSelected_of_isInternalAt _ z (ih z hz)
  · exact reachable_target_from_internal_subset_aux N _ M rfl

end PlaneNVBMeshV2
end SpaceTimeOptimality.Optimality
