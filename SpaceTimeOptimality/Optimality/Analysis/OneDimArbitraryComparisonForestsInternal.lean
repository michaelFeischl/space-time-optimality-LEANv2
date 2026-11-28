module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimFineComparisonForestsInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimePartitionCover

/-! Actual spatial comparators on any coarsening of the competitor time
partition, even when the competitor's spatial forests are ungraded. -/

public section

open Set Classical

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
local notation "Mesh" => OneDimForestMesh domain roots

private theorem group_overlay {ι : Type*} (A : Finset ι) (N : Mesh) (M : ι → Mesh) :
    ∃ U : Mesh, N.Refines U ∧ (∀ j∈A,(M j).Refines U) ∧
      (∀ V : Mesh, N.Refines V → (∀ j∈A,(M j).Refines V) → U.Refines V) ∧
      U.cells.length≤N.cells.length+∑ j∈A,(M j).cells.length := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨N,N.refines_refl,by simp,fun _ h _ => h,by simp⟩
  | @insert j A hj ih =>
    obtain ⟨U,hN,hM,hmin,hcount⟩ := ih
    let J := (M j).treeJoin U
    have hU : U.Refines J := (M j).refines_treeJoin_right U
    refine ⟨J,OneDimForestMesh.refines_trans hN hU,?_,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact (M _).refines_treeJoin_left U
      · exact OneDimForestMesh.refines_trans (hM k h) hU
    · intro V hV hall
      exact OneDimForestMesh.refines_treeJoin_least (hall j (Finset.mem_insert_self ..))
        (hmin V hV (fun l hl => hall l (Finset.mem_insert_of_mem hl)))
    · rw [Finset.sum_insert hj]
      exact ((M j).cells_length_treeJoin_le U).trans ((Nat.add_le_add_left hcount _).trans_eq (by omega))

/-- The time coarsening's actual uniform floors and all contained spatial
meshes of an arbitrary admissible Q have graded comparison refinements
of total size at most K #Q. The constant is uniform in all partitions and
data, and no grading is imposed on Q. -/
theorem oneDimCoarsePath_gradedComparisonForests_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {m : ℕ // 0<m}) (T : {t : ℝ // 0<t})
      (Cr : {c : ℝ // 0<c}) (Q : OneDimSpaceTimeMesh domain roots T) (_ : Q.IsAdmissible Cg Cr)
      (C : TimePartition T), (∀ j : Fin Q.time.slabCount, ∃ i : Fin C.slabCount, Q.time.slab j⊆C.slab i) →
      let N := fun i => OneDimUniformFloor.mesh domain roots gStar Cg Cr
        ⟨C.cut i.succ-C.cut i.castSucc,sub_pos.mpr (C.cut_strictMono i.castSucc_lt_succ)⟩
      ∃ S : Fin C.slabCount → OneDimForestMesh domain roots,
        (∀ i,(N i).Refines (S i) ∧ (S i).IsTwoToOneGraded ∧
          ∀ j, Q.time.slab j⊆C.slab i → (Q.spatial j).Refines (S i)) ∧
        (∑ i,(S i).cells.length)≤K*Q.prismCount := by
  obtain ⟨K,hK⟩ := OneDimUniformFloor.mesh_cells_le_comparator_internal gStar Cg
  refine ⟨3*(K+1),?_⟩
  intro domain roots T Cr Q hQ C hco N
  let parent := fun j => (hco j).choose
  have hp j : Q.time.slab j⊆C.slab (parent j) := (hco j).choose_spec
  have huniq j i (h : Q.time.slab j⊆C.slab i) : parent j=i := by
    by_contra hn
    obtain ⟨t,ht⟩ := Q.time.slab_nonempty j
    exact (C.slabs_disjoint (parent j) i hn).le_bot ⟨hp j ht,h ht⟩
  let J := fun i => Finset.univ.filter (fun j => parent j=i)
  have hsurj (i : Fin C.slabCount) : (J i).Nonempty := by
    obtain ⟨t,ht⟩ := C.slab_nonempty i
    have hu : t∈⋃ j,Q.time.slab j := by
      rw [Q.time.iUnion_slab_eq_Ioc,← C.iUnion_slab_eq_Ioc]
      exact mem_iUnion.mpr ⟨i,ht⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    have he : parent j=i := by
      by_contra hn
      exact (C.slabs_disjoint (parent j) i hn).le_bot ⟨hp j hj,ht⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  let group := fun i => ∑ j∈J i,(Q.spatial j).cells.length
  have hfloor i : (N i).cells.length≤K*group i := by
    obtain ⟨j,hj⟩ := hsurj i
    have he := (Finset.mem_filter.mp hj).2
    have hbounds := (Ioc_subset_Ioc_iff (Q.time.cut_strictMono j.castSucc_lt_succ)).mp (he ▸ hp j)
    have hd : Q.time.slabLength j≤C.cut i.succ-C.cut i.castSucc := sub_le_sub hbounds.1 hbounds.2
    have ho := hK domain roots Cr ⟨_,sub_pos.mpr (C.cut_strictMono i.castSucc_lt_succ)⟩ (Q.reducedSpatial j)
      (fun c hc => (hQ.2 j c hc).trans (mul_le_mul_of_nonneg_left hd Cr.property.le))
    apply ho.trans (Nat.mul_le_mul_left _ _)
    exact (OneDimForestMesh.cells_length_le_of_refines (Q.reducedSpatial_refines_current_internal j)).trans
      (Finset.single_le_sum (f := fun l => (Q.spatial l).cells.length) (fun _ _ => Nat.zero_le _) hj)
  have ex i := group_overlay (J i) (N i) Q.spatial
  let A := fun i => (ex i).choose
  let S := fun i => ((A i).exists_gradedCompletion_physical_internal).choose
  have ha i := (ex i).choose_spec
  have hs i := ((A i).exists_gradedCompletion_physical_internal).choose_spec
  refine ⟨S,fun i => ⟨OneDimForestMesh.refines_trans (ha i).1 (hs i).1,(hs i).2.1,?_⟩,?_⟩
  · intro j h
    exact OneDimForestMesh.refines_trans ((ha i).2.1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,huniq j i h⟩)) (hs i).1
  · have htot : (∑ i,group i)=Q.prismCount := by
      rw [show (∑ i,group i)=∑ j,(Q.spatial j).cells.length from Finset.sum_fiberwise Finset.univ parent _]
      exact Fin.sum_univ_def _
    rw [← htot,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply (hs i).2.2.trans
    apply (Nat.mul_le_mul_left 3 ((ha i).2.2.2.trans (Nat.add_le_add_right (hfloor i) (group i)))).trans_eq
    ring

end SpaceTimeOptimality.Optimality
