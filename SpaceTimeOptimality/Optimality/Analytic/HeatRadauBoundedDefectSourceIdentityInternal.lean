module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauBoundedDefectLp
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauDefectSubdivisionInternal

/-! The degree-bounded literal Radau defect equals the actual interpolation error on the entire source carrier. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {tEnd : {t : ℝ // 0 < t}}

theorem TimePartition.radauSourcePolynomialDefectLpInternal_ae
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : TimePartition tEnd) (s : Fin I.slabCount) (j : ℕ)
    (p : {q : PolynomialModule ℝ E // ∀ m, j + 2 < m → q.coeff m = 0}) :
    ∀ᵐ t ∂volume.restrict (I.slab s), ∀ ht : t ∈ I.slab s,
      I.radauSourcePolynomialDefectLpInternal s j p t = PolynomialModule.eval t p.val -
        (I.rightRadauInterpolation s j E
          ⟨fun u : I.slab s => PolynomialModule.eval u.val p.val,
            (heatTemporalPolynomial_eval_continuous_internal p.val).comp continuous_subtype_val⟩).val
          ⟨t, ht⟩ := by
  let D := heatRadauNodalPolynomialInternal (I.rightRadauNode s j) •
    PolynomialModule.single ℝ 0 (p.val.coeff (j + 2))
  have hclass : ⇑(I.radauSourcePolynomialDefectLpInternal s j p) =ᵐ[volume.restrict (I.slab s)]
      fun t => (heatRadauNodalPolynomialInternal (I.rightRadauNode s j)).eval t •
        p.val.coeff (j + 2) := by
    have he := (heatPolynomialModule_eval_memLp_Ioc_internal D _ _
      (I.cut_strictMono s.castSucc_lt_succ)).coeFn_toLp
    simpa only [TimePartition.radauSourcePolynomialDefectLpInternal,
      heatPolynomialModule_evalLp_Ioc_internal, TimePartition.slab, D,
      PolynomialModule.eval_smul, PolynomialModule.eval_single, pow_zero, one_smul] using he
  filter_upwards [hclass] with t ht
  intro hmem
  have hpoint := I.radauDefect_pointwise_internal s j p.val p.property ⟨t, hmem⟩
  simpa only [TimePartition.radauDefectInputInternal] using ht.trans hpoint.symm

end SpaceTimeOptimality.Optimality
