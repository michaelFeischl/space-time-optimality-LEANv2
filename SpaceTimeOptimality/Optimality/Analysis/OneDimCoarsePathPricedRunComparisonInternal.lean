module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimCoarsePathComparisonPriceInternal
public import SpaceTimeOptimality.Optimality.Analysis.OneDimPhysicalComparisonPathInternal

/-! Comparing the actual capped search and all minimizing ties with the
spatial complexity and estimator of an arbitrary interval competitor. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

/-- At any feasible coarse time path, the competitor's measured spatial
bound, size and actual temporal price suffice to retain the path and
control every score minimizer. Q may be unrelated to F and ungraded. -/
theorem oneDimCoarsePath_pricedRunComparison_internal (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {m : ℕ // 0 < m}) (T : {t : ℝ // 0 < t})
      [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
      (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Cr : {c : ℝ // 0 < c})
      (P : OneDimSpaceTimeMesh domain roots T) (hP : P.IsAdmissible Cg Cr) (R : ℝ) (hR : 0 ≤ R)
      (F Q : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P)
      (C : TimePartition T) (_ : ∀ j : Fin Q.val.time.slabCount,∃ i : Fin C.slabCount,Q.val.time.slab j⊆C.slab i)
      (catalog : Finset (ℝ × ℝ)) (hcat : TimePartition.IsTimeForestCatalog k P.time F.val.time catalog)
      (_ : C∈TimePartition.retainedTilings catalog Cg)
      (u₀ : SpatialH10 ⟨1,by decide⟩ domain.openDomain)
      (_ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R F u₀ f hf →
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R Q u₀ f hf →
      ∀ (β : NNReal) (_ : 0<β) (B : ℕ)
        (out : (ℝ × ℝ) → Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal))),
      let sF := oneDimRadauSolution domain roots T p k Cg Cr P hP F f u₀.value.val
      let η (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P) :=
        oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
      let e := oneDimPhysicalSearchWeightInternal F.val p k sF f
      let N := fun z : catalog => OneDimUniformFloor.mesh domain roots gStar Cg Cr
        ⟨z.val.2-z.val.1,sub_pos.mpr (hcat.node_left_lt_right_internal z.val z.property)⟩
      let start := oneDimPracticalInitialPriceInternal hcat sF.val.val f hf u₀
      let time := fun z => (oneDimPracticalTimeNodeInternal hcat sF.val.val f hf z).2
      let jump := oneDimPracticalInterfacePriceInternal hcat sF.val.val f hf
      let space := fun z => (out z).elim 0 fun q => oneDimFiniteSearchLeafSumInternal F.val z e q.1
      let cost := fun z => (out z).elim 0 fun q => q.1.cells.length
      let temp := C.tilingPrice start time (fun _ => 0) jump (fun _ => 0) β
      let upper := (temp:ℝ)+(2*R^2+1)*(η F+η Q)^2+(β:ℝ)*(K*Q.val.prismCount:ℕ)
      let paths := TimePartition.retainedTilings (catalog.filter fun z => (out z).isSome) Cg
      let score := fun A : TimePartition T => A.tilingPrice start time space jump cost β
      (∀ z : catalog, (N z).PricedRunInternal (oneDimFiniteSearchWeightInternal F.val z.val e) β B (fun _ => 0) (out z.val)) →
      upper≤(β:ℝ)*B → C∈paths ∧ (score C:ℝ)≤3*upper ∧
        ∀ A∈paths,(∀ Q'∈paths,score A≤score Q') → (score A:ℝ)≤3*upper := by
  obtain ⟨K,hK⟩ := oneDimCoarsePath_gradedComparisonPrice_internal gStar Cg
  refine ⟨K,?_⟩
  intro domain roots T inst p k Cr P hP R hR F Q C hsub catalog hcat hpath u₀ h₀ f hf hrF hrQ β hβ B out
  intro sF η e N start time jump space cost temp upper paths score hr hcap
  obtain ⟨S,hS,hcount,_,hsp⟩ := hK domain roots T p k Cr P hP R hR F Q C hsub u₀ h₀ f hf hrF hrQ
  let z := fun i : Fin C.slabCount => (C.cut i.castSucc,C.cut i.succ)
  let E := fun i => oneDimFiniteSearchLeafSumInternal F.val (z i) e (S i)
  let L := temp+∑ i, (E i+β*(S i).cells.length)
  have hL : (L:ℝ)≤upper := by
    have hcount' : (∑ i : Fin C.slabCount, ((S i).cells.length:ℝ))≤(K*Q.val.prismCount:ℕ) := by exact_mod_cast hcount
    change ((temp+∑ i, (E i+β*(S i).cells.length):NNReal):ℝ)≤_
    push_cast
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have he : (∑ i : Fin C.slabCount, (E i:ℝ))≤(2*R^2+1)*(η F+η Q)^2 := hsp
    dsimp only [upper]
    rw [← add_assoc]
    exact add_le_add (add_le_add (le_refl (temp:ℝ)) he) (mul_le_mul_of_nonneg_left hcount' (NNReal.coe_nonneg β))
  have hretain : L≤β*B := by exact_mod_cast hL.trans hcap
  obtain ⟨hc,hscore⟩ := oneDimPhysicalPricedSearch_comparatorPath_internal F.val p k Cg Cr gStar hcat sF f hf u₀
    β hβ B out C hpath S hr (fun i => ⟨(hS i).1,(hS i).2.1⟩) hretain
  have hscore' : (score C:ℝ)≤3*upper :=
    (show (score C:ℝ)≤3*(L:ℝ) by exact_mod_cast hscore).trans (mul_le_mul_of_nonneg_left hL (by norm_num))
  exact ⟨hc,hscore',fun A _ hmin => (NNReal.coe_le_coe.mpr (hmin C hc)).trans hscore'⟩

end SpaceTimeOptimality.Optimality
