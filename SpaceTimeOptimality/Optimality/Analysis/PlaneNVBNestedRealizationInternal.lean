module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedSpatialStageInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNestedFloorClosureInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReachabilityCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Temporal.MarkedEqualSectionGradingInternal

/-! Existence of the planar model's nested refinement for every mark,
with actual equal subdivisions, minimal conforming marked patch closures
and reverse-CFL completion. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "TimeMesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

theorem exists_nestedRealization_internal (P : TimeMesh) (k : {n : ℕ // 2≤n}) (Cg : {c : ℝ // 1≤c})
    (Cr : {c : ℝ // 0<c}) (hg : P.time.IsForwardGraded Cg) (S : Finset P.BulkTagInternal) :
    let marked := P.time.closedTimeMarksInternal k Cg (Finset.univ.filter fun i => Sum.inl i∈S)
    ∃ Q : TimeMesh, Relation.ReflTransGen (RefinementStepInternal k) P Q ∧ Q.IsAdmissibleInternal Cg Cr ∧
      (∀ i∈marked,∀ b : Fin (temporalSubdivisionCount k),∃ q,Q.time.slab q=P.time.equalChildSlab i k b) ∧
      (∀ i∉marked,∃ q,Q.time.slab q=P.time.slab i) ∧
      ∀ q,∃ i,Q.time.slab q⊆P.time.slab i ∧
        ∀ z∈P.markedSpatialRequestsInternal S i,PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path := by
  intro marked
  obtain ⟨U,href⟩ := P.exists_markedSpatialStage_internal S
  let A : TimeMesh := ⟨P.time,U⟩
  have start : Relation.ReflTransGen (RefinementStepInternal k) P A :=
    spatial_family_reachable_internal k P.time P.spatial U (fun i => (href i).1)
  obtain ⟨I,ht,grade,child,same⟩ := P.time.exists_forwardGraded_markedEqualSections_internal k Cg hg
    (Finset.univ.filter fun i => Sum.inl i∈S)
  obtain ⟨N,lift,old⟩ := A.lift_time_refinement_internal I k ht
  let V : TimeMesh := ⟨I,N⟩
  let Q := V.nestedFloorCompletionInternal Cr
  have reach : Relation.ReflTransGen (RefinementStepInternal k) V Q :=
    spatial_family_reachable_internal k I N Q.spatial (V.nestedFloorCompletion_refines_internal Cr)
  refine ⟨Q,(start.trans lift).trans reach,V.nestedFloorCompletion_admissible_internal Cg Cr grade,child,same,?_⟩
  intro q
  obtain ⟨i,hi,he⟩ := old q
  refine ⟨i,hi,?_⟩
  intro z hz
  have h := (href i).2.1 z hz
  change N q=U i at he
  rw [← he] at h
  exact (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (V.nestedFloorCompletion_refines_internal Cr q) z h

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
