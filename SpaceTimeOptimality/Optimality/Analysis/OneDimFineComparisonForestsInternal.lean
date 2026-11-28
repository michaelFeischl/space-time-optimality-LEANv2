module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimFiniteSearchCapInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedComparisonPatchesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionGradedInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNeighborOverlayCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFloorComparisonCountInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReachableReducedMeshInternal

/-! On the fine time partition the true floor and graded fine forest
supply a zero finite-error comparator of total size linear in #F. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
local notation "Mesh" => OneDimForestMesh domain roots

/-- A single uniform bound for the actual comparison forests precedes the
domain, fine data and fine mesh. In particular their cap does not depend
on the maximum generation of its spatial leaves. -/
theorem oneDimFinePath_zeroErrorForests_internal (gStar : ℕ) (Cg : {c : ℝ // 1≤c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {m : ℕ // 0<m}) (T : {t : ℝ // 0<t})
      (Cr : {c : ℝ // 0<c}) (F : OneDimSpaceTimeMesh domain roots T) (_ : F.IsAdmissible Cg Cr),
      let z := fun i : Fin F.time.slabCount => (F.time.cut i.castSucc,F.time.cut i.succ)
      let N := fun i => OneDimUniformFloor.mesh domain roots gStar Cg Cr
        ⟨(z i).2-(z i).1, sub_pos.mpr (F.time.cut_strictMono i.castSucc_lt_succ)⟩
      ∃ S : Fin F.time.slabCount → OneDimForestMesh domain roots,
        (∀ i,(N i).Refines (S i) ∧ (F.spatial i).Refines (S i) ∧ (S i).IsTwoToOneGraded) ∧
        (∀ e i,oneDimFiniteSearchLeafSumInternal F (z i) e (S i)=0) ∧
        (∑ i,(S i).cells.length)≤K*F.prismCount := by
  obtain ⟨K,hK⟩ := OneDimUniformFloor.mesh_cells_le_comparator_internal gStar Cg
  refine ⟨K+3,?_⟩
  intro domain roots T Cr F hF z N
  let G := fun i => ((F.spatial i).exists_gradedCompletion_physical_internal).choose
  have hG (i) := ((F.spatial i).exists_gradedCompletion_physical_internal).choose_spec
  let S := fun i => (N i).treeJoin (G i)
  have hNF (i) : (N i).cells.length≤K*(F.spatial i).cells.length := by
    have h := hK domain roots Cr ⟨(z i).2-(z i).1,sub_pos.mpr (F.time.cut_strictMono i.castSucc_lt_succ)⟩
      (F.reducedSpatial i) (hF.2 i)
    exact h.trans (Nat.mul_le_mul_left K (OneDimForestMesh.cells_length_le_of_refines (F.reducedSpatial_refines_current_internal i)))
  have hRef (i) : (F.spatial i).Refines (S i) :=
    OneDimForestMesh.refines_trans (hG i).1 ((N i).refines_treeJoin_right (G i))
  refine ⟨S,fun i => ⟨(N i).refines_treeJoin_left _,hRef i,(N i).treeJoin_isTwoToOneGraded _
    (oneDimUniformGenerationMesh_isTwoToOneGraded domain roots _) (hG i).2.1⟩,?_,?_⟩
  · intro e i
    apply Finset.sum_eq_zero
    intro c hc
    apply oneDimFiniteSearchWeight_eq_zero_of_not_internal
    intro j hj
    have he : j=i := by
      by_contra hn
      obtain ⟨t,ht⟩ := F.time.slab_nonempty j
      exact (F.time.slabs_disjoint j i hn).le_bot ⟨ht,hj ht⟩
    subst j
    exact fun hin => (S i).not_internalCell_of_mem_cells c (List.mem_toFinset.mp hc)
      (OneDimForestMesh.internalCells_mono_of_refines_internal (hRef i) hin)
  · change _≤(K+3)*((List.finRange F.time.slabCount).map (fun i => (F.spatial i).cells.length)).sum
    rw [← Fin.sum_univ_def,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    apply ((N i).cells_length_treeJoin_le (G i)).trans
    rw [Nat.add_mul]
    exact Nat.add_le_add (hNF i) (hG i).2.2

end SpaceTimeOptimality.Optimality
