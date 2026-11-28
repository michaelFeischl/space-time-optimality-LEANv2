module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBComparisonForestInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRealizedCandidateInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRefinedLeafStatusInternal

/-! The unique least spatial overlay of the terminal mesh contains every
active and outgoing reduced FE space at every earlier reachable level. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0 < t}}

local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a := a))

private theorem active_refines_overlay (F : SpaceTime) (M : Mesh)
    (hM : ∀ i, Ref (F.spatial i) M) (k : {d : ℕ // 2 ≤ d})
    (P : SpaceTime)
    (h : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P F)
    (i : Fin P.time.slabCount) : Ref (P.spatial i) M := by
  obtain ⟨x, hx⟩ := P.time.slab_nonempty i
  have hx' : x ∈ ⋃ j, F.time.slab j := by
    rw [F.time.iUnion_slab_eq_Ioc, ← P.time.iUnion_slab_eq_Ioc]
    exact mem_iUnion.mpr ⟨i, hx⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
  obtain ⟨l, hl, hr⟩ := (P.reachable_parent_internal h).2 j
  have hli : l = i := by
    by_contra hne
    exact disjoint_left.mp (P.time.slabs_disjoint _ _ hne) (hl hj) hx
  subst l
  exact hr.trans (hM j)

/-- The common spatial forest is the least conforming refinement of all
terminal active forests. This same unique mesh contains all earlier active
and reduced FE spaces, for every polynomial degree and every nested block. -/
theorem PlaneNVBSpaceTimeMeshV2.quasiOrthogonalityOverlay_existsUnique_internal
    (F : SpaceTime) :
    ∃! M : Mesh,
      (∀ i, Ref (F.spatial i) M) ∧
      (∀ N : Mesh, (∀ i, Ref (F.spatial i) N) → Ref M N) ∧
      ∀ (k : {d : ℕ // 2 ≤ d}) (P : SpaceTime),
        Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P F →
        ∀ (p : {d : ℕ // 1 ≤ d}) (i : Fin P.time.slabCount),
          planeNVBConformingFESpace p (P.spatial i) ⊆ planeNVBConformingFESpace p M ∧
          planeNVBConformingFESpace p (planeNVBReducedSpatialInternal P.time P.spatial i) ⊆
            planeNVBConformingFESpace p M := by
  classical
  obtain ⟨M, _, hall, hleast, _⟩ := PlaneNVBMeshV2.exists_finiteOverlay_internal
    Finset.univ (F.spatial ⟨0, F.time.slabCount_pos⟩) F.spatial
  have hM : ∀ i, Ref (F.spatial i) M := fun i => hall i (Finset.mem_univ i)
  have least : ∀ N : Mesh, (∀ i, Ref (F.spatial i) N) → Ref M N :=
    fun N hN => hleast N (hN _) (fun i _ => hN i)
  refine ⟨M, ⟨hM, least, ?_⟩, ?_⟩
  · intro k P h p i
    have ha := active_refines_overlay F M hM k P h i
    have hr := (P.reduced_refines_adjacent_internal i i (Or.inl rfl)).trans ha
    exact ⟨(P.spatial i).feSpace_subset_of_history_internal M p
        ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp ha),
      (planeNVBReducedSpatialInternal P.time P.spatial i).feSpace_subset_of_history_internal M p
        ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp hr)⟩
  · intro N hN
    have hNM := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (hN.2.1 M hM)
    have hMN := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp (least N hN.1)
    exact N.eq_of_internal_history_iff M (fun node => ⟨hNM node, hMN node⟩)

end SpaceTimeOptimality.Optimality
