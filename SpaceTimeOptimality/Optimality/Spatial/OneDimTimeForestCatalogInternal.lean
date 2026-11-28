module

public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimPrismCountRefinementInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshCount
import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementPropertiesInternal

/-! Candidate time forests for reachable one-dimensional space-time meshes. -/

public section

namespace SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh

variable {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
  {tEnd : {t : ℝ // 0 < t}}

/-- Each time leaf has at least one physical spatial cell. -/
theorem slabCount_le_prismCount (F : OneDimSpaceTimeMesh domain rootCount tEnd) :
    F.time.slabCount ≤ F.prismCount := by
  unfold prismCount
  rw [← Fin.sum_univ_def]
  have hle := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
    (g := fun i : Fin F.time.slabCount => (F.spatial i).cells.length)
    (fun i _ => rootCount.property.trans_le (F.spatial i).rootCount_le_cells_length)
  simpa using hle

/-- A reachable admissible fine mesh supplies a full candidate path before
the cap is applied, with at most twice its physical prism count in time nodes. -/
theorem exists_timeForestCatalog_of_admissible_reachable
    (k : {q : ℕ // 2 ≤ q}) (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P F : OneDimSpaceTimeMesh domain rootCount tEnd)
    (h : P.Reachable k F) (hF : F.IsAdmissible Cgrad CrCFL) :
    ∃ C : Finset (ℝ × ℝ), TimePartition.IsTimeForestCatalog k P.time F.time C ∧
      F.time ∈ TimePartition.retainedTilings C Cgrad ∧
      C.card + P.time.slabCount ≤ 2 * F.prismCount := by
  obtain ⟨C, hC⟩ := TimePartition.exists_timeForestCatalog_of_refinement
    (reachable_initial_slab_refinement k P F h).1
  refine ⟨C, hC, TimePartition.mem_retainedTilings_of_leaves F.time C Cgrad
    ?_ hC.roots_leaves_subset.2, hC.card_add_initial_le.trans
      (Nat.mul_le_mul_left _ (slabCount_le_prismCount F))⟩
  intro i j hsucc
  unfold TimePartition.successor at hsucc
  split at hsucc
  · rename_i hlt
    cases hsucc
    exact hF.1 i hlt
  · cases hsucc

end SpaceTimeOptimality.Optimality.OneDimSpaceTimeMesh
