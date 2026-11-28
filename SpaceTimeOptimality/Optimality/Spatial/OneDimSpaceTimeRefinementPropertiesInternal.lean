module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestRefinesLattice
public import SpaceTimeOptimality.Optimality.Semantics.TimeEqualMSectionRefinement

/-!
# Geometric consequences of one-dimensional space-time reachability

Every final slab has an initial containing slab, and its physical spatial
forest mesh refines the mesh originally assigned there. Time cuts arise from
finite equal-section steps at the fixed degree.
-/

public section

namespace SpaceTimeOptimality.Optimality

private theorem TimePartition.slab_cast
    {tEnd : {t : ℝ // 0 < t}}
    {A B : TimePartition tEnd} (h : A = B)
    (i : Fin A.slabCount) :
    A.slab i = B.slab (Fin.cast (congrArg TimePartition.slabCount h) i) := by
  cases h
  rfl

private theorem OneDimSpaceTimeMesh.spatialStep_pointwiseRefines
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    {P Q : OneDimSpaceTimeMesh domain rootCount tEnd}
    (h : P.IsSpatialStep Q) :
    ∃ htime : P.time = Q.time,
      ∀ i : Fin P.time.slabCount,
        (P.spatial i).Refines
          (Q.spatial (Fin.cast (congrArg TimePartition.slabCount htime) i)) := by
  obtain ⟨htime, chosen, root, hsplit, hroots, hslabs⟩ := h
  refine ⟨htime, ?_⟩
  intro i
  by_cases hi : i = chosen
  · subst i
    apply ((P.spatial chosen).refines_iff_structurallyRefines
      (Q.spatial (Fin.cast (congrArg TimePartition.slabCount htime) chosen))).mpr
    intro other
    by_cases ho : other = root
    · subst other
      exact hsplit.refines
    · rw [hroots other ho]
      exact OneDimTreeRefines.refl _
  · rw [hslabs i hi]
    exact OneDimForestMesh.refines_refl _

private theorem OneDimSpaceTimeMesh.oneStep_geometry
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (k : {k : ℕ // 2 ≤ k})
    {P Q : OneDimSpaceTimeMesh domain rootCount tEnd}
    (h : P.IsOneStep k Q) :
    P.time.IsEqualMSectionRefinement k Q.time ∧
      ∀ q : Fin Q.time.slabCount,
        ∃ i : Fin P.time.slabCount,
          Q.time.slab q ⊆ P.time.slab i ∧
            (P.spatial i).Refines (Q.spatial q) := by
  rcases h with hspatial | htemporal
  · obtain ⟨htime, hpoint⟩ :=
      OneDimSpaceTimeMesh.spatialStep_pointwiseRefines hspatial
    constructor
    · change Relation.ReflTransGen
        (fun A B : TimePartition tEnd => A.IsEqualMSectionStep B k)
        P.time Q.time
      rw [htime]
    · intro q
      let i : Fin P.time.slabCount :=
        Fin.cast (congrArg TimePartition.slabCount htime.symm) q
      refine ⟨i, ?_, ?_⟩
      · have hslab : Q.time.slab q = P.time.slab i := by
          simpa only [i] using TimePartition.slab_cast htime.symm q
        rw [hslab]
      · simpa [i] using hpoint i
  · obtain ⟨hstep, split, _, hparents⟩ := htemporal
    constructor
    · exact Relation.ReflTransGen.single hstep
    · intro q
      obtain ⟨i, hcontains, hchild, hsame⟩ := hparents q
      refine ⟨i, hcontains, ?_⟩
      by_cases hi : i = split
      · subst i
        exact (hchild rfl).choose_spec.2
      · obtain ⟨_, hmesh⟩ := hsame hi
        rw [hmesh]
        exact OneDimForestMesh.refines_refl _

/-- Finite one-dimensional space-time reachability preserves temporal
equal-section refinement and physical spatial refinement from an initial
containing slab, with no grading restriction. -/
theorem OneDimSpaceTimeMesh.reachable_initial_slab_refinement
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {tEnd : {t : ℝ // 0 < t}}
    (k : {k : ℕ // 2 ≤ k})
    (Q₀ Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (h : Q₀.Reachable k Q) :
    Q₀.time.IsEqualMSectionRefinement k Q.time ∧
      ∀ q : Fin Q.time.slabCount,
        ∃ i : Fin Q₀.time.slabCount,
          Q.time.slab q ⊆ Q₀.time.slab i ∧
            (Q₀.spatial i).Refines (Q.spatial q) := by
  change Relation.ReflTransGen
    (fun P Q : OneDimSpaceTimeMesh domain rootCount tEnd => P.IsOneStep k Q)
    Q₀ Q at h
  induction h with
  | refl =>
      constructor
      · exact Relation.ReflTransGen.refl
      · intro q
        exact ⟨q, Set.Subset.rfl, OneDimForestMesh.refines_refl _⟩
  | tail hrel hstep ih =>
      obtain ⟨htimeOld, hspatialOld⟩ := ih
      obtain ⟨htimeStep, hspatialStep⟩ := oneStep_geometry k hstep
      constructor
      · exact htimeOld.trans htimeStep
      · intro q
        obtain ⟨j, hqj, hjq⟩ := hspatialStep q
        obtain ⟨i, hji, hij⟩ := hspatialOld j
        exact ⟨i, hqj.trans hji, OneDimForestMesh.refines_trans hij hjq⟩

end SpaceTimeOptimality.Optimality
