module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauModelEstimatorInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimNestedMarkedProperInternal

/-! A genuine nested step for the physical interval estimator, on the
actual admissible comparison meshes of the adaptive algorithm. -/

public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
  (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
  (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
  (Q₀ : OneDimSpaceTimeMesh domain rootCount tEnd) (hQ₀ : Q₀.IsAdmissible Cgrad CrCFL)
  (Q : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀)
  (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
  (u₀ : SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain)
  (hload : OneDimModelLoadHasInitialH1Internal domain rootCount tEnd Q₀ load)

/-- Every legal pooled marking at positive measured estimator yields a unique
admissible successor for this marking, and that successor differs from the
current mesh. Its spatial geometry is the algorithm's specified output. -/
theorem oneDimModel_existsUnique_proper_nestedStep_internal
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun q => (η (.inr q)).val) θ.val M) :
    ∃! V : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀,
      Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight V.val ∧
      Q.val.Reachable k V.val ∧ V ≠ Q := by
  classical
  let η := oneDimRadauModelLocalIndicatorSqInternal domain rootCount tEnd p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload
  let ft := fun i => (η (.inl i)).val
  let fx := fun q => (η (.inr q)).val
  have ht : 0 < Q.val.bulkTotalSq ft fx := by
    rw [Q.val.bulkTotalSq_eq]
    exact (sq_pos_of_pos hpos).trans_eq (oneDimRadauModelEstimatorInternal_sq domain rootCount tEnd
      p k Cgrad CrCFL Q₀ hQ₀ Q load u₀ hload)
  have hM : M.Nonempty := by
    by_contra! h
    have hmass := Q.val.bulkMarkedSq_pos_of_legal ft fx θ.val M θ.property.1 ht hm
    simpa [h, OneDimSpaceTimeMesh.bulkMarkedSq] using hmass
  have hparts : M.toLeft.Nonempty ∨ M.toRight.Nonempty := by
    obtain ⟨tag,htag⟩ := hM
    rcases tag with i|q
    · exact Or.inl ⟨i,Finset.mem_toLeft.mpr htag⟩
    · exact Or.inr ⟨q,Finset.mem_toRight.mpr htag⟩
  obtain ⟨U,hU,hr,ha,_⟩ := Q.val.exists_nestedMarkedRefinement_internal k Cgrad CrCFL Q.property.2 M.toLeft M.toRight
  let V : OneDimAdmissibleComparisonMesh domain rootCount tEnd k Cgrad CrCFL Q₀ :=
    ⟨U,Q.property.1.trans hr,ha⟩
  have hne := OneDimSpaceTimeMesh.nestedMarkedOutput_ne_of_nonempty_internal k Cgrad CrCFL Q.property.2
    M.toLeft M.toRight hU hparts
  refine ⟨V,⟨hU,hr,fun h => hne (congrArg Subtype.val h)⟩,?_⟩
  intro W hW
  exact Subtype.ext ((Q.val.existsUnique_nestedMarkedOutput_internal k Cgrad CrCFL M.toLeft M.toRight).unique hW.1 hU)

end SpaceTimeOptimality.Optimality
