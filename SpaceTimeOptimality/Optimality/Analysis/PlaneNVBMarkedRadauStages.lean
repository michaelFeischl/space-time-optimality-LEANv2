module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMarkedSpatialInterpolation
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBInvDiameterRefinement
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBRadauQuasiInterpolationStages
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReducedCellSizeInternal

/-! Marked active and outgoing spatial interpolation at the physical Radau nodes. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "V" => SpatialH10 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω
local notation "H" => SpatialL2 (Subtype.mk 2 (Nat.zero_lt_succ 1)) Ω
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
private theorem restrict_of_restricted_eq (M N : Mesh) (m : Fin M.val.leafNodes.length)
    (n : Fin N.val.leafNodes.length) (sub : (a.nodeTriangle (N.val.leafNodes.get n)).triangle.closedInterior ⊆
      (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior) (u v : H)
    (eq : M.cellL2RestrictionInternal _ (List.get_mem _ m) u=M.cellL2RestrictionInternal _ (List.get_mem _ m) v) :
    N.cellL2RestrictionInternal _ (List.get_mem _ n) u=N.cellL2RestrictionInternal _ (List.get_mem _ n) v := by
  have eu := M.cellL2Restriction_ae_internal _ (List.get_mem _ m) u
  rw [eq] at eu
  apply Lp.ext
  exact (N.cellL2Restriction_ae_internal _ (List.get_mem _ n) u).trans
    (((eu.symm.trans (M.cellL2Restriction_ae_internal _ (List.get_mem _ m) v)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume sub))).trans (N.cellL2Restriction_ae_internal _ (List.get_mem _ n) v).symm)

/-- At each node one spatial interpolant works for all the marked triangles.
At the final node it reproduces on their outgoing parents before restriction. -/
theorem PlaneNVBSpaceTimeMeshV2.exists_markedRadauStages
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {d : ℕ // 1≤d})
    (k : {d : ℕ // 2≤d}) (C : ℝ) (marked : ∀ M : Mesh,M.HasMarkedSpatialInterpolation p C)
    (S : (i : Fin Q.time.slabCount) → Finset (Fin (Q.spatial i).val.leafNodes.length)) :
    let red := planeNVBReducedSpatialInternal Q.time Q.spatial
    let parent := planeNVBReducedCellIndexInternal Q.time Q.spatial
    let K (M : Mesh) (l : Fin M.val.leafNodes.length) := (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior
    ∃ A : (i : Fin Q.time.slabCount) → (l : Fin (k.val-2+2)) → V →ₗ[ℝ] Q.localRadauStageSpaceInternal p k i l,
      (∀ i l u,(red i).fullInvDiameterMassNormInternal (u.value.val-(A i l u).val.value.val)+‖A i l u‖≤C*‖u‖) ∧
      ∀ i l u, (∀ n ∈ S i,heatCellwiseDegreeLE ⟨2,Nat.zero_lt_succ 1⟩ Ω p
        (if l=Fin.last (k.val-2+1) then K (red i) (parent i n) else K (Q.spatial i) n) u) →
        ∀ n ∈ S i, (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n) (A i l u).val.value.val =
          (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n) u.value.val := by
  classical
  intro red parent K
  let last := Fin.last (k.val-2+1)
  have each (i : Fin Q.time.slabCount) (l : Fin (k.val-2+2)) :
      ∃ A : V →ₗ[ℝ] Q.localRadauStageSpaceInternal p k i l,
        (∀ u,(red i).fullInvDiameterMassNormInternal (u.value.val-(A u).val.value.val)+‖A u‖≤C*‖u‖) ∧
        ∀ u, (∀ n ∈ S i,heatCellwiseDegreeLE ⟨2,Nat.zero_lt_succ 1⟩ Ω p
          (if l=last then K (red i) (parent i n) else K (Q.spatial i) n) u) →
          ∀ n ∈ S i, (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n) (A u).val.value.val =
            (Q.spatial i).cellL2RestrictionInternal _ (List.get_mem _ n) u.value.val := by
    have sub := planeNVBReducedCell_contains_internal Q.time Q.spatial i
    by_cases h : l=last
    · obtain ⟨A,bound,reproduce⟩ := marked (red i) ((S i).image (parent i))
      have incl : planeNVBConformingFESubmoduleInternal p (red i) ≤ Q.localRadauStageSpaceInternal p k i l := by
        rw [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,ite_eq_left h]
      refine ⟨(Submodule.inclusion incl).comp A.toLinearMap,bound,?_⟩
      intro u hu n hn
      apply restrict_of_restricted_eq (red i) (Q.spatial i) (parent i n) n (sub n)
      apply reproduce u _ _ (Finset.mem_image_of_mem _ hn)
      rintro m hm
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hm
      simpa only [ite_eq_left h] using hu n hn
    · obtain ⟨A,bound,reproduce⟩ := marked (Q.spatial i) (S i)
      have incl : planeNVBConformingFESubmoduleInternal p (Q.spatial i) ≤ Q.localRadauStageSpaceInternal p k i l := by
        rw [PlaneNVBSpaceTimeMeshV2.localRadauStageSpaceInternal,ite_eq_right h]
      refine ⟨(Submodule.inclusion incl).comp A.toLinearMap,fun u => ?_,?_⟩
      · exact (add_le_add ((red i).fullInvDiameterMassNorm_le_of_refinement (Q.spatial i)
          (parent i) sub _) le_rfl).trans (bound u)
      · intro u hu
        apply reproduce u
        simpa only [ite_eq_right h] using hu
  choose A bound reproduce using each
  exact ⟨A,bound,reproduce⟩

end SpaceTimeOptimality.Optimality
