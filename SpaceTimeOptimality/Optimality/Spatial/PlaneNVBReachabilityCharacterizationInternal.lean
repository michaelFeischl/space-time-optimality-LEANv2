module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSpaceTimeRefinementInternal

/-! Characterization of planar refinement reachability from arbitrary
slabwise conforming starting meshes. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "TimeMesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

theorem spatial_family_reachable_internal (k : {d : ℕ // 2≤d}) (I : TimePartition T)
    (M N : Fin I.slabCount → Mesh) (h : ∀ i,Ref (M i) (N i)) :
    Relation.ReflTransGen (RefinementStepInternal k) (⟨I,M⟩ : TimeMesh) ⟨I,N⟩ := by
  classical
  let part := fun (A : Finset (Fin I.slabCount)) (i : Fin I.slabCount) => if i∈A then N i else M i
  have reach (A : Finset (Fin I.slabCount)) : Relation.ReflTransGen (RefinementStepInternal k) (⟨I,M⟩ : TimeMesh) ⟨I,part A⟩ := by
    induction A using Finset.induction_on with
    | empty => simpa [part] using (Relation.ReflTransGen.refl (r:=RefinementStepInternal k) (a:=(⟨I,M⟩ : TimeMesh)))
    | @insert i A hi ih =>
      let set := fun (v : Mesh) => (⟨I,Function.update (part A) i v⟩ : TimeMesh)
      have one (v w : Mesh) (t : PlaneNVBMeshV2.FixedPatchStep v w) : RefinementStepInternal k (set v) (set w) := by
        have patch : PlaneNVBMeshV2.FixedPatchStep (Function.update (part A) i v i) w := by rwa [Function.update_self]
        simpa only [set,Function.update_idem] using RefinementStepInternal.space (k:=k) I (Function.update (part A) i v) i w patch
      have lift := Relation.ReflTransGen.lift set one _ _ (h i)
      have old : Function.update (part A) i (M i)=part A := by
        funext l
        by_cases he : l=i <;> simp [Function.update,he,part,hi]
      have next : Function.update (part A) i (N i)=part (insert i A) := by
        funext l
        by_cases he : l=i <;> simp [Function.update,he,part]
      change Relation.ReflTransGen (RefinementStepInternal k) (⟨I,Function.update (part A) i (M i)⟩ : TimeMesh) ⟨I,Function.update (part A) i (N i)⟩ at lift
      rw [old,next] at lift
      exact ih.trans lift
  simpa [part] using reach Finset.univ

theorem lift_time_refinement_internal (P : TimeMesh) (I : TimePartition T) (k : {d : ℕ // 2≤d})
    (h : P.time.IsEqualMSectionRefinement k I) :
    ∃ S : Fin I.slabCount → Mesh,Relation.ReflTransGen (RefinementStepInternal k) P ⟨I,S⟩ ∧
      ∀ q,∃ i,I.slab q⊆P.time.slab i ∧ S q=P.spatial i := by
  change Relation.ReflTransGen (fun A B : TimePartition T => A.IsEqualMSectionStep B k) P.time I at h
  induction h with
  | refl => exact ⟨P.spatial,.refl,fun i => ⟨i,Subset.rfl,rfl⟩⟩
  | @tail A B _ step ih =>
    obtain ⟨S,hs,old⟩ := ih
    obtain ⟨split,range,cls⟩ := A.classify_actualEqualMSectionSlab_for_spaceTime B k step
    choose parent sub child unchanged using cls
    let out := fun q => S (parent q)
    have lift : RefinementStepInternal k (⟨A,S⟩ : TimeMesh) ⟨B,out⟩ := by
      apply RefinementStepInternal.time _ _ step split range
      intro q
      refine ⟨parent q,sub q,?_,fun ne => ⟨unchanged q ne,rfl⟩⟩
      intro eq
      obtain ⟨j,hj⟩ := child q eq
      exact ⟨j,hj,.refl⟩
    refine ⟨out,hs.tail lift,?_⟩
    intro q
    obtain ⟨i,hi,he⟩ := old (parent q)
    exact ⟨i,(sub q).trans hi,he⟩

theorem reachable_iff_time_spatial_internal (P Q : TimeMesh) (k : {d : ℕ // 2≤d}) :
    Relation.ReflTransGen (RefinementStepInternal k) P Q ↔
      P.time.IsEqualMSectionRefinement k Q.time ∧ ∀ q,∃ i,Q.time.slab q⊆P.time.slab i ∧ Ref (P.spatial i) (Q.spatial q) := by
  refine ⟨reachable_parent_internal,?_⟩
  rintro ⟨time,spatial⟩
  obtain ⟨S,lift,old⟩ := P.lift_time_refinement_internal Q.time k time
  apply lift.trans (spatial_family_reachable_internal k Q.time S Q.spatial ?_)
  intro q
  obtain ⟨b,hb,he⟩ := old q
  obtain ⟨i,hi,hr⟩ := spatial q
  have eq : b=i := by
    by_contra ne
    obtain ⟨t,ht⟩ := Q.time.slab_nonempty q
    exact (P.time.slabs_disjoint _ _ ne).le_bot ⟨hb ht,hi ht⟩
  rwa [he,eq]

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
