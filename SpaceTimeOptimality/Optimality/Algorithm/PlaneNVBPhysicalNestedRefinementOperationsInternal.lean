module

import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorOffsetPropertiesInternal
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalNestedRefinement
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedSpatialStageInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNestedFloorClosureInternal
public import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionGradingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloor

/-! The literal phase event is equivalent to closure of the temporal marks and both prescribed floor orders. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem previousIndex_eq_internal {n : ℕ} (i : Fin n) :
    (if 0 < i.val then
      (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n) else i) =
      overlayPrevIndex i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [overlayPrevIndex]
      · simp only [Fin.val_succ, Nat.add_sub_cancel, overlayPrevIndex, Fin.cases_succ]
        apply Fin.ext
        rfl


theorem physicalNestedRefinement_iff_operations_internal {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {d : ℕ // 2≤d}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (S : Finset P.BulkTagInternal) :
    IsPlaneNVBPhysicalNestedRefinement P Q k Cg Cr S ↔ (
  let marks := P.time.closedTimeMarksInternal k Cg (Finset.univ.filter fun i => Sum.inl i∈S)
  let Ref := Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))
  (∀ i∈marks,∀ b : Fin (temporalSubdivisionCount k),∃ q,Q.time.slab q=P.time.equalChildSlab i k b) ∧
  (∀ i∉marks,∃ q,Q.time.slab q=P.time.slab i) ∧
  ∃ (parent : Fin Q.time.slabCount → Fin P.time.slabCount)
    (M : Fin P.time.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a),
    (∀ q,Q.time.slab q⊆P.time.slab (parent q)) ∧
    (∀ i,Ref (P.spatial i) (M i) ∧
      (P.markedSpatialRequestsInternal S i=∅ → M i=P.spatial i) ∧
      ∀ z∈P.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((M i).val.refinement z.root) z.path) ∧
    let inherited : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T := ⟨Q.time,fun q => M (parent q)⟩
    ((∀ q,Q.spatial q=(inherited.nestedFloorCompletionInternal Cr).spatial q) ∨
      ∃ M' : Fin P.time.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        (∀ q,Q.spatial q=M' (parent q)) ∧
        ∀ i,
          let contains := fun V => Ref (M i) V ∧ ∀ q,parent q=i →
            Ref (inherited.nestedSlabFloorInternal Cr q) V ∧
            Ref (inherited.nestedSlabFloorInternal Cr (overlayPrevIndex q)) V
          contains (M' i) ∧ ∀ V,contains V → Ref (M' i) V)) := by
  classical
  have floors (s : {t : ℝ // 0<t}) : a.slabFloor 0 ⟨1,le_rfl⟩ Cr s=a.slabFloorInternal 0 ⟨1,le_rfl⟩ Cr s := by
    unfold PlaneNVBInitialV2.slabFloor PlaneNVBInitialV2.slabFloorInternal
    dsimp only
    rw [a.uniformFloorOffset_eq_legacy_internal]
  let seed := Finset.univ.filter (fun i : Fin P.time.slabCount => Sum.inl i∈S)
  let force := P.time.forcesSuccessorInternal k Cg
  let marked := Finset.univ.filter (fun j : Fin P.time.slabCount => ∃ i∈seed,Relation.ReflTransGen force i j)
  have eqMarks : marked=P.time.closedTimeMarksInternal k Cg seed := by
    obtain ⟨contains,closed,least⟩ := P.time.closedTimeMarksInternal_spec k Cg seed
    apply Finset.Subset.antisymm
    · intro j hj
      obtain ⟨i,hi,chain⟩ := (Finset.mem_filter.mp hj).2
      clear hj
      induction chain with
      | refl => exact contains hi
      | tail _ e ih => exact closed _ ih _ e
    · apply least marked
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,.refl⟩
      · intro i hi j edge
        obtain ⟨l,hl,chain⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,hl,chain.tail edge⟩
  dsimp only [marked,force,TimePartition.forcesSuccessorInternal,seed] at eqMarks
  unfold IsPlaneNVBPhysicalNestedRefinement
  simp only [←eqMarks,floors,previousIndex_eq_internal,PlaneNVBSpaceTimeMeshV2.markedSpatialRequestsInternal,PlaneNVBSpaceTimeMeshV2.nestedFloorCompletionInternal,PlaneNVBSpaceTimeMeshV2.nestedSlabFloorInternal]
  rfl

end SpaceTimeOptimality.Optimality
