module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalNestedRefinementOperationsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReachabilityCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBComparisonMesh

/-! Every bulk-valid marking admits an actual nested refinement in the original comparison class. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

theorem exists_physicalNestedRefinement_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {d : ℕ // 2≤d}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (grade : P.time.IsForwardGraded Cg) (S : Finset P.BulkTagInternal) :
    ∃ Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T,
      IsPlaneNVBPhysicalNestedRefinement P Q k Cg Cr S ∧
      Relation.ReflTransGen (RefinementStepInternal k) P Q ∧ Q.IsAdmissibleInternal Cg Cr := by
  classical
  choose U hU unique using fun i =>
    (P.spatial i).existsUnique_markedClosure_internal (P.markedSpatialRequestsInternal S i)
  have empty (i : Fin P.time.slabCount) (he : P.markedSpatialRequestsInternal S i=∅) :
      U i=P.spatial i := by
    symm
    apply unique i
    refine ⟨.refl,?_,?_⟩
    · intro z hz
      rw [he] at hz
      exact False.elim (Finset.notMem_empty z hz)
    · intro V ref _
      exact ref
  let A : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T := ⟨P.time,U⟩
  have start : Relation.ReflTransGen (RefinementStepInternal k) P A :=
    spatial_family_reachable_internal k P.time P.spatial U (fun i => (hU i).1)
  obtain ⟨I,time,graded,children,unchanged⟩ :=
    P.time.exists_forwardGraded_markedEqualSections_internal k Cg grade
      (Finset.univ.filter fun i => Sum.inl i∈S)
  obtain ⟨N,lift,old⟩ := A.lift_time_refinement_internal I k time
  choose parent sub same using old
  have hN : N=fun q => U (parent q) := funext same
  let V : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T := ⟨I,fun q => U (parent q)⟩
  have toV : Relation.ReflTransGen (RefinementStepInternal k) A V := by
    change Relation.ReflTransGen (RefinementStepInternal k) A ⟨I,fun q => U (parent q)⟩
    rw [←hN]
    exact lift
  let Q := V.nestedFloorCompletionInternal Cr
  have finish : Relation.ReflTransGen (RefinementStepInternal k) V Q :=
    spatial_family_reachable_internal k I V.spatial Q.spatial
      (V.nestedFloorCompletion_refines_internal Cr)
  refine ⟨Q,?_,(start.trans toV).trans finish,
    V.nestedFloorCompletion_admissible_internal Cg Cr graded⟩
  apply (physicalNestedRefinement_iff_operations_internal ..).2
  refine ⟨children,unchanged,parent,U,sub,?_,?_⟩
  · intro i
    exact ⟨(hU i).1,empty i,(hU i).2.1⟩
  · left
    intro q
    rfl

/-- The same source event preserves the original actual comparison class
and records the new local refinement history. -/
theorem exists_physicalNestedRefinement_comparison_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (k : {d : ℕ // 2≤d}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (current : P.ComparisonMeshInternal k Cg Cr)
    (S : Finset current.val.BulkTagInternal) :
    ∃ next : P.ComparisonMeshInternal k Cg Cr,
      IsPlaneNVBPhysicalNestedRefinement current.val next.val k Cg Cr S ∧
      Relation.ReflTransGen (RefinementStepInternal k) current.val next.val := by
  obtain ⟨next,event,reach,admissible⟩ :=
    current.val.exists_physicalNestedRefinement_internal k Cg Cr current.property.2.1 S
  exact ⟨⟨next,current.property.1.trans reach,admissible⟩,event,reach⟩

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
