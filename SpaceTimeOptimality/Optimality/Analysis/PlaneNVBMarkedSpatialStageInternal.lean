module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedClosureInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeSuccessor

/-! The conforming spatial part of one model nested refinement, before
time subdivision and the reverse-CFL completion. -/

@[expose] public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

/-- Only requests coming from marked prisms contribute. Split the active
cell on its own slab, and the old containing reduced cell wherever it is
still a leaf on this slab or its actual successor. -/
noncomputable def markedSpatialRequestsInternal (S : Finset Q.BulkTagInternal) (i : Fin Q.time.slabCount) :
    Finset (PlaneNVBNode r) := by
  classical
  exact (Finset.univ.filter (fun q : Q.PrismTagInternal => Sum.inr q∈S)).biUnion fun q =>
    let cell := (Q.spatial q.1).val.leafNodes.get q.2
    let R := planeNVBReducedSpatialInternal Q.time Q.spatial q.1
    let old := R.val.leafNodes.get (planeNVBReducedCellIndexInternal Q.time Q.spatial q.1 q.2)
    (if q.1=i then {cell} else ∅) ∪
    (if (q.1=i ∨ Q.time.successor q.1=some i) ∧ old∈(Q.spatial i).val.leafNodes then {old} else ∅)

theorem markedSpatialRequests_own_internal (S : Finset Q.BulkTagInternal) (q : Q.PrismTagInternal)
    (h : Sum.inr q∈S) :
    (Q.spatial q.1).val.leafNodes.get q.2∈Q.markedSpatialRequestsInternal S q.1 := by
  classical
  apply Finset.mem_biUnion.mpr
  exact ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_union_left _ (by simp)⟩

theorem markedSpatialRequests_reduced_internal (S : Finset Q.BulkTagInternal) (q : Q.PrismTagInternal)
    (h : Sum.inr q∈S) (i : Fin Q.time.slabCount) (hi : q.1=i ∨ Q.time.successor q.1=some i) :
    let R := planeNVBReducedSpatialInternal Q.time Q.spatial q.1
    let old := R.val.leafNodes.get (planeNVBReducedCellIndexInternal Q.time Q.spatial q.1 q.2)
    old∈(Q.spatial i).val.leafNodes → old∈Q.markedSpatialRequestsInternal S i := by
  classical
  intro R old leaf
  apply Finset.mem_biUnion.mpr
  refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,Finset.mem_union_right _ ?_⟩
  change old∈(if _ ∧ old∈(Q.spatial i).val.leafNodes then {old} else ∅)
  simp [hi,leaf]

/-- All spatial requests have one least conforming realization on each slab
by finite genuine NVB patch steps, for every marking set. -/
theorem exists_markedSpatialStage_internal (S : Finset Q.BulkTagInternal) :
    ∃ U : Fin Q.time.slabCount → Mesh,∀ i,Ref (Q.spatial i) (U i) ∧
      (∀ z∈Q.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((U i).val.refinement z.root) z.path) ∧
      ∀ V,Ref (Q.spatial i) V →
        (∀ z∈Q.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt (V.val.refinement z.root) z.path) → Ref (U i) V := by
  choose U h using fun i => ((Q.spatial i).existsUnique_markedClosure_internal (Q.markedSpatialRequestsInternal S i)).exists
  exact ⟨U,h⟩

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
