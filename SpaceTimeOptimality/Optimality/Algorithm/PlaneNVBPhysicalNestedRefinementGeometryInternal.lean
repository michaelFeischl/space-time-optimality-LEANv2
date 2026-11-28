module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalNestedRefinementOperationsInternal
public import SpaceTimeOptimality.Optimality.Temporal.RetainedTilingSiblingCompletenessInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReachabilityCharacterizationInternal

/-! Every physical refinement event has the time sections and spatial subdivisions required by estimator reduction. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

private theorem time_refinement_of_exact_sections
    {T : {t : ℝ // 0<t}} (P Q : TimePartition T) (k : {d : ℕ // 2≤d})
    (marks : Finset (Fin P.slabCount))
    (children : ∀ i∈marks,∀ b : Fin (temporalSubdivisionCount k),∃ q,Q.slab q=P.equalChildSlab i k b)
    (unchanged : ∀ i∉marks,∃ q,Q.slab q=P.slab i) : P.IsEqualMSectionRefinement k Q := by
  classical
  obtain ⟨I,history,Ichild,Isame⟩ := P.exists_markedEqualSections_internal k marks
  have allSlabs : ∀ q : Fin Q.slabCount,∃ v : Fin I.slabCount,Q.slab q=I.slab v := by
    intro q
    obtain ⟨x,hx⟩ := Q.slab_nonempty q
    have hxP : x∈⋃ i,P.slab i := by
      rw [P.iUnion_slab_eq_Ioc,←Q.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨q,hx⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxP
    have unique {u : Fin Q.slabCount} (hu : x∈Q.slab u) : q=u := by
      by_contra hne
      exact (Q.slabs_disjoint q u hne).le_bot ⟨hx,hu⟩
    by_cases hm : i∈marks
    · obtain ⟨b,hb⟩ := P.mem_equalChildSlab_of_mem_parent i k hi
      obtain ⟨u,hu⟩ := children i hm b
      have hqu := unique (hu.symm ▸ hb)
      obtain ⟨v,hv⟩ := Ichild i hm b
      exact ⟨v,(congrArg Q.slab hqu).trans (hu.trans hv.symm)⟩
    · obtain ⟨u,hu⟩ := unchanged i hm
      have hqu := unique (hu.symm ▸ hi)
      obtain ⟨v,hv⟩ := Isame i hm
      exact ⟨v,(congrArg Q.slab hqu).trans (hu.trans hv.symm)⟩
  have eq : Q=I := I.eq_of_all_slabs_are_slabs_internal Q allSlabs
  rw [eq]
  exact history

theorem physicalNestedRefinement_geometry_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}}
    (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {d : ℕ // 2≤d}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (S : Finset P.BulkTagInternal)
    (event : IsPlaneNVBPhysicalNestedRefinement P Q k Cg Cr S) :
    let marks := P.time.closedTimeMarksInternal k Cg (Finset.univ.filter fun i => Sum.inl i∈S)
    Relation.ReflTransGen (RefinementStepInternal k) P Q ∧
      (∀ i∈marks,∀ b : Fin (temporalSubdivisionCount k),∃ q,Q.time.slab q=P.time.equalChildSlab i k b) ∧
      (∀ i∉marks,∃ q,Q.time.slab q=P.time.slab i) ∧
      ∀ q,∃ i,Q.time.slab q⊆P.time.slab i ∧
        ∀ z∈P.markedSpatialRequestsInternal S i,
          PlaneNVBTree.isInternalAt ((Q.spatial q).val.refinement z.root) z.path := by
  classical
  intro marks
  rcases (physicalNestedRefinement_iff_operations_internal ..).1 event with ⟨children,unchanged,parent,M,sub,stage,floors⟩
  have post (q : Fin Q.time.slabCount) :
      Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))
        (M (parent q)) (Q.spatial q) := by
    rcases floors with child | ⟨M',final,contains⟩
    · rw [child q]
      exact (⟨Q.time,fun q => M (parent q)⟩ :
        PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T).nestedFloorCompletion_refines_internal Cr q
    · rw [final q]
      exact (contains (parent q)).1.1
  have time : P.time.IsEqualMSectionRefinement k Q.time :=
    time_refinement_of_exact_sections P.time Q.time k marks children unchanged
  have reach : Relation.ReflTransGen (RefinementStepInternal k) P Q :=
    (reachable_iff_time_spatial_internal P Q k).mpr
      ⟨time,fun q => ⟨parent q,sub q,(stage (parent q)).1.trans (post q)⟩⟩
  refine ⟨reach,children,unchanged,?_⟩
  intro q
  refine ⟨parent q,sub q,?_⟩
  intro z hz
  exact (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (post q) z
    ((stage (parent q)).2.2 z hz)

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
