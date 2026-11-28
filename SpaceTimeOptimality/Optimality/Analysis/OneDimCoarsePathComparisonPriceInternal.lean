module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimArbitraryComparisonForestsInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimTruncatedForestPriceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedFamilyCitedComparisonInternal

/-! The actual graded spatial comparison forests on a coarsening of an
arbitrary competitor's time partition satisfy both price inequalities. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The spatial part of the time-meet comparison. The forests are
graded, refine the prescribed physical floors and every contributing
competitor mesh, have total size bounded before the domain and data
are chosen, and have true spatial price controlled by the measured
estimators at the fine mesh and competitor. The two indicated
reliability uses may be discharged by any source-valid route. -/
theorem oneDimCoarsePath_gradedComparisonPrice_internal (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) :
    ∃ K : ℕ, ∀ (domain : SpatialInterval) (roots : {m : ℕ // 0 < m}) (T : {t : ℝ // 0 < t})
      [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
      (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Cr : {c : ℝ // 0 < c})
      (P : OneDimSpaceTimeMesh domain roots T) (hP : P.IsAdmissible Cg Cr) (R : ℝ) (hR : 0 ≤ R)
      (F Q : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P)
      (C : TimePartition T) (_ : ∀ j : Fin Q.val.time.slabCount,∃ i : Fin C.slabCount,Q.val.time.slab j⊆C.slab i)
      (u₀ : SpatialH10 ⟨1,by decide⟩ domain.openDomain)
      (_ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨1,by decide⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))
      (hf : OneDimModelLoadHasInitialH1Internal domain roots T P f),
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R F u₀ f hf →
      OneDimCitedReliabilityAtInternal P p k Cg Cr hP R Q u₀ f hf →
      let n (i : Fin C.slabCount) := OneDimUniformFloor.mesh domain roots gStar Cg Cr
        ⟨C.cut i.succ-C.cut i.castSucc,sub_pos.mpr (C.cut_strictMono i.castSucc_lt_succ)⟩
      let sF := oneDimRadauSolution domain roots T p k Cg Cr P hP F f u₀.value.val
      let η (M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr P) :=
        oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr P hP M f u₀.value.val hf
      ∃ S : Fin C.slabCount → OneDimForestMesh domain roots,
        (∀ i,(n i).Refines (S i) ∧ (S i).IsTwoToOneGraded ∧
          ∀ j,Q.val.time.slab j⊆C.slab i → (Q.val.spatial j).Refines (S i)) ∧
        (∑ i,(S i).cells.length) ≤ K*Q.val.prismCount ∧
        (∑ i,oneDimSearchForestPriceInternal p sF.val.val f (C.slab i) (S i)) ≤ (2*R^2+1)*(η F+η Q)^2 ∧
        (∑ i,(oneDimFiniteSearchLeafSumInternal F.val (C.cut i.castSucc,C.cut i.succ)
          (oneDimPhysicalSearchWeightInternal F.val p k sF f) (S i) : ℝ)) ≤ (2*R^2+1)*(η F+η Q)^2 := by
  obtain ⟨K,hK⟩ := oneDimCoarsePath_gradedComparisonForests_internal gStar Cg
  refine ⟨K,?_⟩
  intro domain roots T inst p k Cr P hP R hR F Q C hsub u₀ h₀ f hf hF hQ n sF η
  obtain ⟨S,hS,hsize⟩ := hK domain roots T Cr Q.val Q.property.2 C hsub
  have hfull := (oneDimSearchForestPrice_regrouped_le_prism_internal p sF.val.val f Q.val C hsub S (fun i => (hS i).2.2)).trans
    (oneDimSearchMesh_comparison_of_reliability_internal P p k Cg Cr hP R hR F Q u₀ h₀ f hf hF hQ)
  exact ⟨S,hS,hsize,hfull,(Finset.sum_le_sum fun i _ =>
    oneDimFiniteSearchLeafSum_le_forestPrice_internal F.val p k sF f C i (S i)).trans hfull⟩

end SpaceTimeOptimality.Optimality
