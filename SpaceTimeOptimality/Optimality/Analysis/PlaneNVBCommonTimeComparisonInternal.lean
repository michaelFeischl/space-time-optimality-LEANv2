module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBComparisonForestInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCommonCoarseningGradingInternal

/-! The linear spatial comparison cost on the actual intersection of
fine and competitor time cuts from the two independent histories. -/

public section

open Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.exists_slab_container_of_cuts_internal {T : {t : ℝ // 0<t}} (C Q : TimePartition T)
    (cuts : (List.ofFn C.cut).toFinset⊆(List.ofFn Q.cut).toFinset) (j : Fin Q.slabCount) :
    ∃ i : Fin C.slabCount,Q.slab j⊆C.slab i := by
  have right : Q.cut j.succ∈Q.slab j := ⟨Q.cut_strictMono j.castSucc_lt_succ,le_rfl⟩
  have cov : Q.cut j.succ∈⋃ i,C.slab i := by
    rw [C.iUnion_slab_eq_Ioc,← Q.iUnion_slab_eq_Ioc]
    exact mem_iUnion.mpr ⟨j,right⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp cov
  have cut : C.cut i.castSucc∈Set.range Q.cut := by
    have h := cuts (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i.castSucc,rfl⟩))
    exact List.mem_ofFn.mp (List.mem_toFinset.mp h)
  have left := Q.cut_le_slab_left_of_lt_right_internal j _ cut hi.1
  exact ⟨i,fun t ht => ⟨left.trans_lt ht.1,ht.2.trans hi.2⟩⟩

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBMeshV2 (Ω : Set NVBPlane) r a
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

/-- The cost constant precedes both meshes, the initial time partition,
and the reverse CFL constant. Each forest is the least conforming overlay
of the uniform floor and exactly the contained competitor meshes. -/
theorem PlaneNVBInitialV2.commonCut_comparisonForests_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ,∀ (Cr : {c : ℝ // 0<c}) (k : {q : ℕ // 2≤q}) (I₀ : TimePartition T) (Q F : SpaceTime),
      I₀.IsEqualMSectionRefinement k Q.time → I₀.IsEqualMSectionRefinement k F.time →
      Q.IsAdmissibleInternal Cg Cr → F.time.IsForwardGraded Cg →
      let C := TimePartition.commonCutPartitionInternal Q.time F.time
      let N := fun i => a.slabFloorInternal gStar Cg Cr ⟨C.slabLength i,C.slabLength_pos i⟩
      C.IsForwardGraded Cg ∧ ∃ S : Fin C.slabCount → Mesh,
        (∀ i,Ref (N i) (S i) ∧ (∀ j,Q.time.slab j⊆C.slab i → Ref (Q.spatial j) (S i)) ∧
          ∀ V,Ref (N i) V → (∀ j,Q.time.slab j⊆C.slab i → Ref (Q.spatial j) V) → Ref (S i) V) ∧
        (∑ i,(S i).val.cells.toFinset.card)≤K*Q.prismCount := by
  obtain ⟨K,hK⟩ := PlaneNVBInitialV2.coarsePath_comparisonForests_internal (a:=a) (T:=T) gStar Cg
  refine ⟨K,?_⟩
  intro Cr k I₀ Q F hq hf aq gf C N
  exact ⟨TimePartition.commonCutPartition_forwardGraded_internal k I₀ Q.time F.time hq hf Cg aq.1 gf,
    hK Cr Q aq C (C.exists_slab_container_of_cuts_internal Q.time
      (TimePartition.commonCutPartitionInternal_cuts_subset_left Q.time F.time))⟩

end SpaceTimeOptimality.Optimality
