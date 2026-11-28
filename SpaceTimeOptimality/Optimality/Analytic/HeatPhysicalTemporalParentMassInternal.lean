module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalTemporalRecomputedInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFixedTrialSpatialReductionInternal

/-! A complete physical parent patch is either its retained slab or all
proper descendant slabs. Both cases share the same perturbation coefficient. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatPhysicalTemporal_parentMass_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (P U : TimePartition T) (j : ℕ)
    (refine : P.IsEqualMSectionRefinement ⟨j+2, by omega⟩ U)
    (i : Fin P.slabCount) (u : PolynomialModule ℝ (SpatialH10 n Ω))
    (v : Fin U.slabCount → PolynomialModule ℝ (SpatialH10 n Ω))
    (hu : ∀ m, j+2 < m → u.coeff m = 0)
    (hv : ∀ q m, j+2 < m → (v q).coeff m = 0)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (η : NNReal) (ηfine : Fin U.slabCount → NNReal)
    (hη : IsHeatPhysicalTemporalIndicatorSqInternal n Ω P j i u f η)
    (hηfine : ∀ q, IsHeatPhysicalTemporalIndicatorSqInternal n Ω U j q (v q) f (ηfine q))
    (δ : ℝ) (hδ : 0 < δ) :
    let S := U.descendantSlabsInternal P i
    let factor := if ∃ q, U.slab q = P.slab i then (1 : ℝ)
      else 1/(temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2
    (∑ q : S, (ηfine q.val).val) ≤
      (1+δ) * (factor*η.val) +
      (1+1/δ) * (Real.sqrt (4*(j+2 : ℝ)/(2*(j+2 : ℝ)-1)))^2 *
        ∑ q : S, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono q.val.castSucc_lt_succ)
          (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v q.val-u))‖^2 := by
  classical
  intro S factor
  by_cases retained : ∃ q, U.slab q = P.slab i
  · obtain ⟨q, same⟩ := retained
    have singleton : S = {q} := by
      ext t
      rw [U.mem_descendantSlabsInternal, Finset.mem_singleton]
      constructor
      · intro sub
        by_contra ne
        obtain ⟨s, hs⟩ := U.slab_nonempty t
        exact (U.slabs_disjoint t q ne).le_bot ⟨hs, same.symm ▸ sub hs⟩
      · rintro rfl
        exact same.subset
    have coefficient : factor = 1 := if_pos ⟨q, same⟩
    have sum_single (weight : Fin U.slabCount → ℝ) : (∑ s : S, weight s.val) = weight q := by
      rw [Finset.sum_coe_sort, singleton, Finset.sum_singleton]
    rw [coefficient, one_mul]
    change (∑ s : S, (ηfine s.val).val) ≤ _
    rw [sum_single (fun t => (ηfine t).val), sum_single (fun t =>
      ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (U.cut_strictMono t.castSucc_lt_succ)
        (PolynomialModule.map ℝ (spatialH10GradientLinear n Ω) (v t-u))‖^2)]
    exact heatPhysicalTemporal_recomputedRetained_internal n Ω P U j i q same
      u (v q) hu (hv q) f η (ηfine q) hη (hηfine q) δ hδ
  · have coefficient : factor = 1/(temporalSubdivisionCount ⟨j+2, by omega⟩ : ℝ)^2 := if_neg retained
    rw [coefficient, one_div_mul_eq_div]
    exact heatPhysicalTemporal_recomputedParent_internal n Ω P U j refine i S
      (fun q => (U.mem_descendantSlabsInternal P i q.val).mp q.property)
      (fun q eq => retained ⟨q, eq.symm⟩) u v hu hv f η ηfine hη hηfine δ hδ

end SpaceTimeOptimality.Optimality
