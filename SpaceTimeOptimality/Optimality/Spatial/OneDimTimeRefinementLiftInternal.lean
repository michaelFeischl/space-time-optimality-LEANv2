module

public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsTemporalStepAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement

/-! Lift actual equal time sections while retaining the spatial forest mesh
of each uniquely containing old slab. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- One equal section of the time partition lifts to an actual temporal
space-time step with no spatial splitting on any new slab. -/
theorem OneDimSpaceTimeMesh.exists_temporalStep_inheritingSpatial_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (P : OneDimSpaceTimeMesh domain rootCount tEnd)
    (T : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (hstep : P.time.IsEqualMSectionStep T k) :
    ∃ s : Fin T.slabCount → OneDimForestMesh domain rootCount,
      P.IsTemporalStep ⟨T, s⟩ k ∧
        ∀ q : Fin T.slabCount, ∀ i : Fin P.time.slabCount,
          T.slab q ⊆ P.time.slab i → s q = P.spatial i := by
  classical
  let parent (q : Fin T.slabCount) : Fin P.time.slabCount :=
    Classical.choose (P.time.actualEqualMSectionSlab_uniqueParent T k hstep q)
  have hparent (q : Fin T.slabCount) :
      T.slab q ⊆ P.time.slab (parent q) :=
    (Classical.choose_spec
      (P.time.actualEqualMSectionSlab_uniqueParent T k hstep q)).1
  have hparent_eq (q : Fin T.slabCount) (i : Fin P.time.slabCount)
      (hi : T.slab q ⊆ P.time.slab i) : parent q = i :=
    ((Classical.choose_spec
      (P.time.actualEqualMSectionSlab_uniqueParent T k hstep q)).2 i hi).symm
  let s : Fin T.slabCount → OneDimForestMesh domain rootCount :=
    fun q => P.spatial (parent q)
  obtain ⟨split, hRange, hclass⟩ :=
    P.time.classify_actualEqualMSectionSlab_for_spaceTime T k hstep
  refine ⟨s, ?_, ?_⟩
  · refine ⟨hstep, split, hRange, ?_⟩
    intro q
    obtain ⟨i, hi, hchild, hsame⟩ := hclass q
    refine ⟨i, hi, ?_, ?_⟩
    · intro hisplit
      obtain ⟨j, hj⟩ := hchild hisplit
      refine ⟨j, hj, ?_⟩
      change (P.spatial split).Refines (P.spatial (parent q))
      rw [hparent_eq q i hi, hisplit]
      exact OneDimForestMesh.refines_refl _
    · intro hnot
      refine ⟨hsame hnot, ?_⟩
      change P.spatial (parent q) = P.spatial i
      rw [hparent_eq q i hi]
  · intro q i hi
    change P.spatial (parent q) = P.spatial i
    rw [hparent_eq q i hi]

/-- Any finite equal-section refinement of an arbitrary time partition lifts
to a space-time reachability chain. Every final spatial mesh is exactly the
mesh of its original containing slab, even when the initial slab meshes vary. -/
theorem OneDimSpaceTimeMesh.exists_timeRefinement_inheritingSpatial_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (P : OneDimSpaceTimeMesh domain rootCount tEnd)
    (T : TimePartition tEnd) (k : {k : ℕ // 2 ≤ k})
    (h : P.time.IsEqualMSectionRefinement k T) :
    ∃ s : Fin T.slabCount → OneDimForestMesh domain rootCount,
      P.Reachable k ⟨T, s⟩ ∧
        ∀ q : Fin T.slabCount,
          ∃ i : Fin P.time.slabCount,
            T.slab q ⊆ P.time.slab i ∧ s q = P.spatial i := by
  change Relation.ReflTransGen
    (fun A B : TimePartition tEnd => A.IsEqualMSectionStep B k) P.time T at h
  induction h with
  | refl =>
      refine ⟨P.spatial, ?_, ?_⟩
      · exact Relation.ReflTransGen.refl
      · intro q
        exact ⟨q, Set.Subset.rfl, rfl⟩
  | @tail A B hprev hstep ih =>
      obtain ⟨s, hreach, hancestor⟩ := ih
      let M : OneDimSpaceTimeMesh domain rootCount tEnd := ⟨A, s⟩
      obtain ⟨s', htemporal, hinherit⟩ :=
        M.exists_temporalStep_inheritingSpatial_internal B k hstep
      refine ⟨s', ?_, ?_⟩
      · change Relation.ReflTransGen
          (OneDimSpaceTimeMesh.IsOneStep k) P ⟨B, s'⟩
        exact hreach.trans (Relation.ReflTransGen.single (Or.inr htemporal))
      · intro q
        obtain ⟨j, hj, _⟩ := A.actualEqualMSectionSlab_uniqueParent B k hstep q
        obtain ⟨i, hi, hmesh⟩ := hancestor j
        exact ⟨i, hj.trans hi, (hinherit q j hj).trans hmesh⟩

end SpaceTimeOptimality.Optimality
