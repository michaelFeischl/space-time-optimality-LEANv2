module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimPhysicalPricedComparatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimFinePathSpatialPriceInternal

/-! Fixed-price retention and score comparison on a graded catalog path
equipped with actual comparison forests, before comparison to arbitrary data. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    {P : TimePartition T} (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "Mesh" => OneDimForestMesh domain roots

/-- For every feasible comparison path, if its temporal score plus the
comparison forests' errors and storage costs meets the cap, its actual
stopping path costs at most three times that comparison score. -/
theorem oneDimPhysicalPricedSearch_comparatorPath_internal (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    {C : Finset (ℝ × ℝ)} (hC : TimePartition.IsTimeForestCatalog k P F.time C)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
    (f : Lp (SpatialL2 n₁ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 n₁ Ω T P f)
    (x : SpatialH10 n₁ Ω) (β : NNReal) (hβ : 0<β) (B : ℕ)
    (out : (ℝ × ℝ) → Option (Mesh × (SpatialInterval → NNReal)))
    (Q : TimePartition T) (hq : Q∈TimePartition.retainedTilings C Cg) (S : Fin Q.slabCount → Mesh) :
    let e := oneDimPhysicalSearchWeightInternal F p k u f
    let N := fun z : C => OneDimUniformFloor.mesh domain roots gStar Cg Cr
      ⟨z.val.2-z.val.1,sub_pos.mpr (hC.node_left_lt_right_internal z.val z.property)⟩
    let z := fun i : Fin Q.slabCount => (Q.cut i.castSucc,Q.cut i.succ)
    let start := oneDimPracticalInitialPriceInternal hC u.val.val f hf x
    let time := fun I => (oneDimPracticalTimeNodeInternal hC u.val.val f hf I).2
    let jump := oneDimPracticalInterfacePriceInternal hC u.val.val f hf
    let temp := Q.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β
    let E := fun i => oneDimFiniteSearchLeafSumInternal F (z i) e (S i)+β*(S i).cells.length
    let L := temp+∑ i,E i
    let space := fun I => (out I).elim 0 fun q => oneDimFiniteSearchLeafSumInternal F I e q.1
    let cost := fun I => (out I).elim 0 fun q => q.1.cells.length
    (∀ I : C, (N I).PricedRunInternal (oneDimFiniteSearchWeightInternal F I.val e) β B (fun _ => 0) (out I.val)) →
    (∀ i, (N ⟨z i,hq.2 i⟩).Refines (S i) ∧ (S i).IsTwoToOneGraded) →
    L≤β*B →
    Q∈TimePartition.retainedTilings (C.filter fun I => (out I).isSome) Cg ∧
      Q.tilingPrice start time space jump cost β≤3*L := by
  intro e N z start time jump temp E L space cost hr hs hL
  have hnode (i : Fin Q.slabCount) := oneDimPhysicalPricedSearch_of_affordable_comparator_internal F p k u f
    (N ⟨z i,hq.2 i⟩) (S i) (oneDimUniformGenerationMesh_isTwoToOneGraded domain roots _)
    (hs i).2 (hs i).1 (z i) β hβ B (out (z i)) ((Finset.single_le_sum (fun j _ => (zero_le : 0≤E j))
      (Finset.mem_univ i)).trans (le_add_self.trans hL)) (hr ⟨z i,hq.2 i⟩)
  constructor
  · refine ⟨hq.1,?_⟩
    intro i
    obtain ⟨M,v,ho,_,_⟩ := hnode i
    refine Finset.mem_filter.mpr ⟨hq.2 i,?_⟩
    rw [show out (Q.cut i.castSucc,Q.cut i.succ)=some (M,v) from ho]
    rfl
  · rw [Q.tilingPrice_eq_temporal_add_spatial_internal]
    have hlocal (i : Fin Q.slabCount) : space (z i)+β*(cost (z i):NNReal)≤3*E i := by
      obtain ⟨M,v,ho,_,hh⟩ := hnode i
      dsimp only [space,cost]
      rw [ho]
      exact hh
    change temp+(∑ i, (space (z i)+β*(cost (z i):NNReal))) ≤3*(temp+∑ i,E i)
    rw [mul_add,Finset.mul_sum]
    exact add_le_add (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (by norm_num : (1:NNReal)≤3) (zero_le : 0≤temp)))
      (Finset.sum_le_sum (fun i _ => hlocal i))

end SpaceTimeOptimality.Optimality
