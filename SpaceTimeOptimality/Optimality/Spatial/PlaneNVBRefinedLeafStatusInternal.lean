module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorBudgetInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayRawHistoryV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloorInternal

/-! Under an actual conforming refinement a coarse leaf stays a leaf or
has been split at its very same tagged address. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem leaf_status {r : ℕ} {t s : BinaryTree Unit} (h : OneDimTreeRefines t s) (b z : PlaneNVBNode r)
    (hz : z∈b.leafNodes t) :
    z∈b.leafNodes s ∨ ∃ p,z.root=b.root ∧ z.path=b.path++p ∧ PlaneNVBTree.isInternalAt s p := by
  induction h generalizing b with
  | leaf s =>
    obtain rfl := List.mem_singleton.mp hz
    cases s with
    | nil => exact .inl (List.mem_singleton_self _)
    | node u l r => cases u; exact .inr ⟨[],rfl,(List.append_nil _).symm,trivial⟩
  | node l r il ir =>
    rcases List.mem_append.mp hz with hl|hr
    · rcases il (b.child false) hl with h|⟨q,eq,ep,spl⟩
      · exact .inl (List.mem_append_left _ h)
      · exact .inr ⟨false::q,eq,by simpa [PlaneNVBNode.child,List.append_assoc] using ep,spl⟩
    · rcases ir (b.child true) hr with h|⟨q,eq,ep,spl⟩
      · exact .inl (List.mem_append_right _ h)
      · exact .inr ⟨true::q,eq,by simpa [PlaneNVBNode.child,List.append_assoc] using ep,spl⟩

theorem PlaneNVBMeshV2.leaf_or_split_of_refinement_internal {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (M N : PlaneNVBMeshV2 Ω r a) (h : Relation.ReflTransGen FixedPatchStep M N)
    (z : PlaneNVBNode r) (hz : z∈M.val.leafNodes) :
    z∈N.val.leafNodes ∨ PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  have ref : OneDimTreeRefines (M.val.refinement i) (N.val.refinement i) := by
    apply (OneDimTreeRefines.iff_internalPaths_subset _ _).mpr
    intro p hp
    exact (PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mp ((fixedPatchReachable_iff_history_internal _ _).mp h
      ⟨i,p⟩ ((PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mpr hp))
  rcases leaf_status ref ⟨i,[]⟩ z hi with hf|⟨p,er,ep,split⟩
  · exact .inl (List.mem_flatMap.mpr ⟨i,by simp,hf⟩)
  · exact .inr (by simpa only [er,ep,List.nil_append] using split)

theorem PlaneNVBSpaceTimeMeshV2.reduced_refines_adjacent_internal {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (i j : Fin Q.time.slabCount)
    (hj : i=j ∨ Q.time.successor i=some j) :
    Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep (planeNVBReducedSpatialInternal Q.time Q.spatial i) (Q.spatial j) := by
  apply (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
  intro z hz
  unfold planeNVBReducedSpatialInternal at hz
  split_ifs at hz with hs
  · have pair := (((PlaneNVBMeshV2.commonCoarsening_characterization _ _ _).mp rfl z).mp hz)
    rcases hj with rfl|h
    · exact pair.1
    · simp only [TimePartition.successor,dif_pos hs,Option.some.injEq] at h
      exact h ▸ pair.2
  · rcases hj with rfl|h
    · exact hz
    · simp [TimePartition.successor,hs] at h

end SpaceTimeOptimality.Optimality
