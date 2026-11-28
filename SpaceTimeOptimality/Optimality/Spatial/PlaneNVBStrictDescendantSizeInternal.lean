module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalAreaInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTreeNoninternalAncestorV2Internal

/-! Physical area decay on the strict descendants needed by the marked
spatial reduction, including reduced outgoing cells. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

private theorem leaf_not_split (b z : PlaneNVBNode r) (tree : BinaryTree Unit) (h : z∈b.leafNodes tree) :
    ∃ s,z.root=b.root ∧ z.path=b.path++s ∧ ¬PlaneNVBTree.isInternalAt tree s := by
  induction tree generalizing b with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],rfl,(List.append_nil _).symm,by simp [PlaneNVBTree.isInternalAt]⟩
  | node u l r ihl ihr =>
    cases u
    rcases List.mem_append.mp h with hl|hr
    · obtain ⟨s,er,ep,ni⟩ := ihl (b.child false) hl
      exact ⟨false::s,er,by simpa [PlaneNVBNode.child,List.append_assoc] using ep,ni⟩
    · obtain ⟨s,er,ep,ni⟩ := ihr (b.child true) hr
      exact ⟨true::s,er,by simpa [PlaneNVBNode.child,List.append_assoc] using ep,ni⟩

/-- Every fine physical leaf has an actual coarse leaf address. When that
coarse address has been split, the fine triangle's physical area is at
most half of its ancestor's area. -/
theorem PlaneNVBMeshV2.refined_leaf_area_internal (M N : PlaneNVBMeshV2 Ω r a)
    (refin : Relation.ReflTransGen FixedPatchStep M N) (z : PlaneNVBNode r) (hz : z∈N.val.leafNodes) :
    ∃ b∈M.val.leafNodes,b.root=z.root ∧ b.path <+: z.path ∧
      (a.nodeTriangle z).triangle.closedInterior⊆(a.nodeTriangle b).triangle.closedInterior ∧
      (PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path →
        volume.real (a.nodeTriangle z).triangle.closedInterior≤volume.real (a.nodeTriangle b).triangle.closedInterior/2) := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  obtain ⟨s,er,ep,ni⟩ := leaf_not_split ⟨i,[]⟩ z (N.val.refinement i) hi
  have es : z.path=s := by simpa using ep
  have nM : ¬PlaneNVBTree.isInternalAt (M.val.refinement i) s := fun h =>
    ni ((fixedPatchReachable_iff_history_internal _ _).mp refin ⟨i,s⟩ h)
  obtain ⟨b,hb,br,bp⟩ := PlaneNVBNode.ancestor_leaf_of_not_internalAt ⟨i,[]⟩ (M.val.refinement i) s nM
  have root : b.root=z.root := br.trans er.symm
  have pref : b.path <+: z.path := by simpa only [es,List.nil_append] using bp
  refine ⟨b,List.mem_flatMap.mpr ⟨i,by simp,hb⟩,root,pref,a.cell_subset_of_path_prefix _ _ root pref,?_⟩
  intro split
  obtain ⟨suffix,he⟩ := pref
  have pos : 0<suffix.length := by
    by_contra! h
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rw [nil,List.append_nil] at he
    exact ni (show PlaneNVBTree.isInternalAt (N.val.refinement i) s by simpa only [br,he,es] using split)
  have eq : a.nodeTriangle z=(a.nodeTriangle b).descendant suffix := by
    change (a.val z.root).descendant z.path=_
    rw [← root,← he]
    exact List.foldl_append
  rw [eq,TwoDimNVBTriangle.area_descendant_internal]
  apply div_le_div_of_nonneg_left (a.nodeTriangle b).area_pos_internal.le (by norm_num)
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤suffix.length from pos)

end SpaceTimeOptimality.Optimality
