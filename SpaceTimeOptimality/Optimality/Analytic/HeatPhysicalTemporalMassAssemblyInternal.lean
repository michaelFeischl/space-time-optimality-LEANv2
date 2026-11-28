module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalParentMassInternal

/-! Assemble recomputed temporal estimates over all actual parent slabs.
The polynomial change is integrated once on each fine slab. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem TimePartition.sum_allDescendants_internal {T : {t : ℝ // 0 < t}}
    (P U : TimePartition T) (parent : Fin U.slabCount → Fin P.slabCount)
    (contained : ∀ q, U.slab q ⊆ P.slab (parent q)) (weight : Fin U.slabCount → ℝ) :
    (∑ i, ∑ q : U.descendantSlabsInternal P i, weight q.val) = ∑ q, weight q := by
  classical
  have groups (i) : U.descendantSlabsInternal P i = Finset.univ.filter (fun q => parent q = i) := by
    ext q
    simp only [U.mem_descendantSlabsInternal, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro sub
      by_contra ne
      obtain ⟨t, ht⟩ := U.slab_nonempty q
      exact (P.slabs_disjoint (parent q) i ne).le_bot ⟨contained q ht, sub ht⟩
    · intro eq
      simpa only [eq] using contained q
  simp only [Finset.sum_coe_sort, groups]
  exact Finset.sum_fiberwise Finset.univ parent weight

theorem heatPhysicalTemporal_massAssembly_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (P U : TimePartition T) (j : ℕ)
    (refine : P.IsEqualMSectionRefinement ⟨j+2, by omega⟩ U)
    (parent : Fin U.slabCount → Fin P.slabCount)
    (contained : ∀ q, U.slab q ⊆ P.slab (parent q))
    (u : Fin P.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (v : Fin U.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (hu : ∀ i m, j+2 < m → (u i).coeff m = 0)
    (hv : ∀ q m, j+2 < m → (v q).coeff m = 0)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (η : Fin P.slabCount → NNReal) (ηfine : Fin U.slabCount → NNReal)
    (hη : ∀ i, IsHeatPhysicalTemporalIndicatorSqInternal n Ω P j i (u i) f (η i))
    (hηfine : ∀ q, IsHeatPhysicalTemporalIndicatorSqInternal n Ω U j q (v q) f (ηfine q))
    (δ : ℝ) (hδ : 0 < δ) :
    let factor := fun i => if ∃ q, U.slab q = P.slab i then (1 : ℝ)
      else 1/(temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2
    (∑ q, (ηfine q).val) ≤ (1+δ) * (∑ i, factor i * (η i).val) +
      (1+1/δ) * (Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)))^2 *
        ∑ q, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v q-u (parent q)))‖^2 := by
  classical
  intro factor
  let error (q : Fin U.slabCount) := ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.castSucc_lt_succ)
    (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v q-u (parent q)))‖^2
  have localBound (i : Fin P.slabCount) := heatPhysicalTemporal_parentMass_internal n Ω P U j
    refine i (u i) v (hu i) hv f (η i) ηfine (hη i) hηfine δ hδ
  have parent_eq (i : Fin P.slabCount) (q : U.descendantSlabsInternal P i) : parent q.val = i := by
    by_contra ne
    obtain ⟨t, ht⟩ := U.slab_nonempty q.val
    exact (P.slabs_disjoint (parent q.val) i ne).le_bot
      ⟨contained q.val ht, ((U.mem_descendantSlabsInternal P i q.val).mp q.property) ht⟩
  have localError (i : Fin P.slabCount) :
      (∑ q : U.descendantSlabsInternal P i,
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.val.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v q.val-u i))‖^2) =
        ∑ q : U.descendantSlabsInternal P i, error q.val := by
    apply Finset.sum_congr rfl
    intro q _
    simp only [error, parent_eq i q]
  have summed := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => localBound i)
  simp only [localError, Finset.sum_add_distrib, ← Finset.mul_sum] at summed
  rw [P.sum_allDescendants_internal U parent contained (fun q => (ηfine q).val),
    P.sum_allDescendants_internal U parent contained error] at summed
  exact summed

end SpaceTimeOptimality.Optimality
