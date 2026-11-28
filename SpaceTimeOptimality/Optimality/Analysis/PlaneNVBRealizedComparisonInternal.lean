module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReachabilityCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSlabFloorInternal

/-! The planar three-neighbor realization is an actual admissible comparison
mesh carrying the measured estimator of the original initial data. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "TimeMesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

private theorem full_tree_height (g : ℕ) : (PlaneNVBUniformTree.fullTree g).height=g := by
  induction g with
  | zero => rfl
  | succ g ih => simp [PlaneNVBUniformTree.fullTree_succ_eq_node,BinaryTree.height,ih]

/-- This realization theorem takes the algorithmic floor and stopping
forest refinements, reuses the original admissibility constants, and
computes the budget on distinct physical prisms. -/
theorem PlaneNVBSpaceTimeMeshV2.exists_realizedComparison_internal (P M : TimeMesh) (k : {d : ℕ // 2≤d})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar B : ℕ)
    (base : ∀ j,Ref (P.spatial j) (PlaneNVBMeshV2.fullGeneration a gStar))
    (time : P.time.IsEqualMSectionRefinement k M.time) (grade : M.time.IsForwardGraded Cg)
    (floor : ∀ i,Ref (a.slabFloorInternal gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩) (M.spatial i))
    (cost : M.prismCount≤B) :
    ∃ U : ComparisonMeshInternal k Cg Cr P,U.val=M.neighborOverlayInternal ∧ U.val.prismCount≤3*B := by
  let U := M.neighborOverlayInternal
  have reach : Relation.ReflTransGen (RefinementStepInternal k) P U := by
    apply (P.reachable_iff_time_spatial_internal U k).mpr
    refine ⟨time,?_⟩
    obtain ⟨S,_,old⟩ := P.lift_time_refinement_internal M.time k time
    intro i
    obtain ⟨j,hj,_⟩ := old i
    let F := a.slabFloorInternal gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩
    have height : Ref (PlaneNVBMeshV2.fullGeneration a gStar) F := by
      apply PlaneNVBMeshV2.fixedPatchReachable_fullGeneration_of_height_internal
      intro t
      change (PlaneNVBUniformTree.fullTree gStar).height≤gStar+_
      rw [full_tree_height]
      omega
    have core : Ref (M.spatial i) (U.spatial i) := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mpr
      fun z hz => ((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inl
        (((PlaneNVBMeshV2.overlay_characterization _ _ _).mp rfl z).mpr (.inr hz)))
    exact ⟨j,hj,(((base j).trans height).trans (floor i)).trans core⟩
  exact ⟨⟨U,reach,M.neighborOverlay_admissible_of_slabFloors_internal gStar Cg Cr grade floor⟩,rfl,
    M.neighborOverlay_prismCount_bounds_internal.2.trans (Nat.mul_le_mul_left 3 cost)⟩

end SpaceTimeOptimality.Optimality
