module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayCellCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBAllConformingTargetsReachableV2Internal

/-! Truncating a conforming competitor to the finite fine search forest
preserves the actual truncated price, decreases the triangle count and
gives a reachable conforming mesh above the search root. -/

public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem tree_price_meet {r : ℕ} (S H : BinaryTree Unit) (b : PlaneNVBNode r) (w : PlaneNVBNode r → NNReal)
    (support : ∀ q,¬PlaneNVBTree.isInternalAt H q → w ⟨b.root,b.path++q⟩=0) :
    ((b.leafNodes (OneDimTreeRefines.meet S H)).map w).sum=((b.leafNodes S).map w).sum := by
  induction S generalizing H b with
  | nil => cases H <;> rfl
  | node v l r il ir =>
    cases v
    cases H with
    | nil =>
      have zero (c : Bool) (q : List Bool) : w ⟨(b.child c).root,(b.child c).path++q⟩=0 := by
        simpa [PlaneNVBNode.child,List.append_assoc] using support (c::q) (by simp [PlaneNVBTree.isInternalAt])
      have hl := il .nil (b.child false) (fun q _ => zero false q)
      have hr := ir .nil (b.child true) (fun q _ => zero true q)
      have strip (t : BinaryTree Unit) : OneDimTreeRefines.meet t .nil=.nil := by cases t <;> rfl
      simp only [strip,PlaneNVBNode.leafNodes,List.map_singleton,List.sum_singleton] at hl hr
      have root : w b=0 := by simpa using support [] (by simp [PlaneNVBTree.isInternalAt])
      have child (c : Bool) : w (b.child c)=0 := by simpa using zero c []
      simp only [strip,PlaneNVBNode.leafNodes,List.map_singleton,List.sum_singleton,List.map_append,List.sum_append,← hl,← hr,root,child,add_zero]
    | node u l' r' =>
      cases u
      have hl := il l' (b.child false) (fun q hn => by
        simpa [PlaneNVBNode.child,List.append_assoc] using support (false::q) hn)
      have hr := ir r' (b.child true) (fun q hn => by
        simpa [PlaneNVBNode.child,List.append_assoc] using support (true::q) hn)
      simp only [OneDimTreeRefines.meet,PlaneNVBNode.leafNodes,List.map_append,List.sum_append,hl,hr]

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

private theorem forest_sum (S : Mesh) (w : PlaneNVBNode r → NNReal) :
    (∑ i : Fin S.val.leafNodes.length,w (S.val.leafNodes.get i))=
      ∑ i : Fin r,(((⟨i,[]⟩ : PlaneNVBNode r).leafNodes (S.val.refinement i)).map w).sum := by
  have conv (L : List (PlaneNVBNode r)) : (∑ i : Fin L.length,w (L.get i))=(L.map w).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map L w)
  rw [conv,Fin.sum_univ_def]
  change (((List.finRange r).flatMap _).map w).sum=_
  induction List.finRange r with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]; rfl

theorem PlaneNVBMeshV2.finiteSearch_meet_price_internal {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (I : TimePartition T) (M : Fin I.slabCount → Mesh) (j : ℕ) (p : {q : ℕ // 1≤q})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (G S H : Mesh)
    (gs : Ref G S) (gh : Ref G H) (cover : ∀ i,I.slab i⊆K.slab s → Ref (M i) H) :
    let U := S.commonCoarsening H
    Ref G U ∧ Ref U H ∧ U.val.cells.toFinset.card≤S.val.cells.toFinset.card ∧
      planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s U=
        planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s S := by
  intro U
  have left : Ref U S := (fixedPatchReachable_iff_history_internal _ _).mpr fun z hz =>
    (((commonCoarsening_characterization _ _ _).mp rfl z).mp hz).1
  refine ⟨(fixedPatchReachable_iff_history_internal _ _).mpr (fun z hz => ((commonCoarsening_characterization _ _ _).mp rfl z).mpr
    ⟨(fixedPatchReachable_iff_history_internal _ _).mp gs z hz,(fixedPatchReachable_iff_history_internal _ _).mp gh z hz⟩),
    (fixedPatchReachable_iff_history_internal _ _).mpr (fun z hz => (((commonCoarsening_characterization _ _ _).mp rfl z).mp hz).2),?_,?_⟩
  · simp only [physical_cells_card_eq_leafNodes_length]
    exact U.val.leafNodes_length_le_of_internal_subset _ ((fixedPatchReachable_iff_history_internal _ _).mp left)
  · let w := planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s
    change (∑ n : Fin U.val.leafNodes.length,w (U.val.leafNodes.get n))=_
    rw [forest_sum]
    change _=(∑ n : Fin S.val.leafNodes.length,w (S.val.leafNodes.get n))
    rw [forest_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show U.val.refinement i=OneDimTreeRefines.meet (S.val.refinement i) (H.val.refinement i) from S.commonCoarsening_refinement_eq_meet_internal H i]
    apply tree_price_meet
    intro q hq
    apply planeNVBSearchCellTruncatedPrice_zero_internal
    intro l hl hin
    exact hq ((fixedPatchReachable_iff_history_internal _ _).mp (cover l hl) ⟨i,q⟩ hin)

end SpaceTimeOptimality.Optimality
