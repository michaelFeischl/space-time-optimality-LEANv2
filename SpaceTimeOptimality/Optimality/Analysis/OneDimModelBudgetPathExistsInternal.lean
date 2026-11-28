module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimFiniteSearchCapInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelLocalPricedSearchInternal
public import SpaceTimeOptimality.Optimality.Temporal.TimeForestCatalogNodeEndpointsInternal

/-! For the actual fine mesh, all spatial searches retain at sufficiently
large budgets, so the temporal graph then has a physical path. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
    (F : OneDimSpaceTimeMesh domain roots T) (P : TimePartition T) (k : {q : ℕ // 2≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (C : Finset (ℝ × ℝ)) (hC : TimePartition.IsTimeForestCatalog k P F.time C)

/-- The cap bound is chosen before all prices, physical weights and tie
choices. Every genuine search from its prescribed uniform floor then retains
a stopping prefix. In particular the fine temporal partition is available
as a path when the required forward grading holds. -/
theorem oneDimModel_eventualPath_internal (hg : F.time.IsForwardGraded Cg) :
    let N := fun (z : C) => OneDimUniformFloor.mesh domain roots gStar Cg Cr
      ⟨z.val.2-z.val.1,sub_pos.mpr (hC.node_left_lt_right_internal z.val z.property)⟩
    ∃ B₀ : ℕ, ∀ B≥B₀, ∀ (e : Fin F.time.slabCount → SpatialInterval → NNReal) (β : NNReal)
      (out : (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal))),
      (∀ z : C, (N z).PricedRunInternal (oneDimFiniteSearchWeightInternal F z.val e) β B (fun _ => 0) (out z.val)) →
      (∀ z∈C,(out z).isSome) ∧ F.time∈TimePartition.retainedTilings (C.filter fun z => (out z).isSome) Cg := by
  classical
  intro N
  have threshold (z : C) := oneDimFiniteSearch_eventualBoundedResult_internal F (N z)
    (oneDimUniformGenerationMesh_isTwoToOneGraded domain roots _)
  let b (z : C) := (threshold z).choose
  refine ⟨Finset.univ.sup b,?_⟩
  intro B hB e β out h
  have hsome (z : C) : (out z.val).isSome := by
    obtain ⟨M,v,ho,_⟩ := (threshold z).choose_spec B
      ((Finset.le_sup (f:=b) (Finset.mem_univ z)).trans hB) z.val e β (fun _ => 0) (out z.val) (h z)
    simp [ho]
  refine ⟨fun z hz => hsome ⟨z,hz⟩,TimePartition.mem_retainedTilings_of_leaves F.time _ Cg hg ?_⟩
  intro z hz
  have hzc := hC.roots_leaves_subset.2 hz
  exact Finset.mem_filter.mpr ⟨hzc,hsome ⟨z,hzc⟩⟩

end SpaceTimeOptimality.Optimality
