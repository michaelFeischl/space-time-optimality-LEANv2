module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimNestedMarkedOutputInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal

/-! Realization of a nested interval refinement for arbitrary time-slab and
prism markings, with the common spatial meshes at the outgoing endpoints. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}

/-- The prescribed time closure, old-leaf bisections, inherited child meshes,
and neighbor floors produce an actual reachable admissible interval mesh.
Both requested bisections survive on every descendant of a marked prism's
time slab. At a new interior time endpoint the common mesh also inherits
the bisection of the original fine leaf. -/
theorem exists_nestedMarkedRefinement_internal (Q : OneDimSpaceTimeMesh domain roots tEnd)
    (k : {d : ℕ // 2 ≤ d}) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (hadm : Q.IsAdmissible Cgrad CrCFL)
    (Mt : Finset (Fin Q.time.slabCount)) (Mx : Finset Q.PrismTag) :
    let S := Q.time.closedTimeMarksInternal k Cgrad Mt
    ∃ U : OneDimSpaceTimeMesh domain roots tEnd,
      Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U ∧ Q.Reachable k U ∧ U.IsAdmissible Cgrad CrCFL ∧
      (∀ i ∈ S, ∀ l : Fin (temporalSubdivisionCount k), ∃ v, U.time.slab v = Q.time.equalChildSlab i k l) ∧
      (∀ i ∉ S, ∃ v, U.time.slab v = Q.time.slab i) ∧
      ∀ p ∈ Mx, ∀ v : Fin U.time.slabCount, U.time.slab v ⊆ Q.time.slab p.1 →
        let T := Q.cellAtPrismTagInternal p
        let C := Q.reducedCellInternal p.1 T
        let F := (Q.spatial p.1).splitMarkedCellsInternal {T.val}
        F.Refines (U.spatial v) ∧
        ((Q.reducedSpatial p.1).splitMarkedCellsInternal {C.val}).Refines (U.reducedSpatial v) ∧
        (∀ w, U.time.successor v = some w → U.time.slab w ⊆ Q.time.slab p.1 →
          F.Refines (U.reducedSpatial v)) := by
  intro S
  have hgrad : Q.time.IsForwardGraded Cgrad := by
    intro i j hs
    unfold TimePartition.successor at hs
    split at hs
    next hi => cases hs; exact hadm.1 i hi
    next => contradiction
  obtain ⟨T,htime,hgraded,hchildren,hrest⟩ :=
    Q.time.exists_forwardGraded_markedEqualSections_internal k Cgrad hgrad Mt
  let A := Q.markedSpatialMeshInternal Mx
  obtain ⟨s,hcarry,hinherit⟩ := A.exists_timeRefinement_inheritingSpatial_internal T k htime
  let B : OneDimSpaceTimeMesh domain roots tEnd := ⟨T,s⟩
  let U := B.closeNestedFloorsInternal CrCFL
  obtain ⟨hfloor,hadmU⟩ := B.closeNestedFloorsInternal_reachable_admissible CrCFL k Cgrad hgraded
  have hAU : A.Reachable k U := hcarry.trans hfloor
  have houtput : Q.IsNestedMarkedOutputInternal k Cgrad CrCFL Mt Mx U :=
    ⟨T,s,⟨hchildren,hrest⟩,hinherit,rfl⟩
  refine ⟨U,houtput,(Q.markedSpatialMeshInternal_reachable k Mx).trans hAU,hadmU,hchildren,hrest,?_⟩
  intro p hp v hv
  have hmark := Q.markedSpatialMeshInternal_refines_both_bisections Mx p hp
  have hvmesh := reachable_refines_spatial_and_reduced_internal k hAU v p.1 hv
  have hf := OneDimForestMesh.refines_trans hmark.1 hvmesh.1
  refine ⟨hf,OneDimForestMesh.refines_trans hmark.2 hvmesh.2,?_⟩
  intro w hs hw
  have hwm := (reachable_refines_spatial_and_reduced_internal k hAU w p.1 hw).1
  unfold TimePartition.successor at hs
  split at hs
  next hi =>
    cases hs
    rw [U.reducedSpatial_of_successor v hi]
    exact OneDimForestMesh.refines_treeMeet_greatest hf (OneDimForestMesh.refines_trans hmark.1 hwm)
  next => contradiction

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
