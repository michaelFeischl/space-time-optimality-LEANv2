module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-! Global L² carrier of degree-bounded polynomials on each actual time slab. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- One global L² class whose restriction to every actual slab is a
degree-`≤j+1` vector polynomial class. -/
noncomputable def TimePartition.rightRadauPiecewisePolynomial
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (j : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  {w : Lp E 2 (volume.restrict (Ioo 0 tEnd.val)) //
    ∀ i : Fin P.slabCount,
      ∃ q : {q : PolynomialModule ℝ E //
          ∀ m : ℕ, j + 1 < m → q.coeff m = 0},
        MemLp.toLp w
          ((Lp.memLp w).mono_measure (by
            change volume.restrict (P.slab i) ≤ volume.restrict (Ioo 0 tEnd.val)
            have h := heatTimeSlabMeasure_le_global_internal tEnd P i
            rw [heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd P i] at h
            exact h)) =
          heatPolynomialModule_evalLp_Ioc_internal
            (P.cut i.castSucc) (P.cut i.succ)
            (P.cut_strictMono i.castSucc_lt_succ) q.val}

end SpaceTimeOptimality.Optimality
