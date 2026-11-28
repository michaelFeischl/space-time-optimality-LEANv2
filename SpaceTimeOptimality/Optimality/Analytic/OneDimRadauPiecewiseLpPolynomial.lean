module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabLpPolynomial
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

@[expose] public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- Global `L²(0,T;V)` classes whose restriction to every actual slab is a
degree-`≤k` polynomial valued in that slab's actual conforming FE space. -/
noncomputable def OneDimRadauPiecewiseLpPolynomial
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) : Type := by
  letI : Fact (Bornology.IsBounded
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact {v : Lp (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
        2 (volume.restrict (Ioo 0 tEnd.val)) //
    ∀ i : Fin Q.time.slabCount,
      ∃ w : OneDimRadauSlabLpPolynomial domain rootCount tEnd Q i p k,
        w.val = MemLp.toLp v
          ((Lp.memLp v).mono_measure (by
            rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd Q.time i]
            exact heatTimeSlabMeasure_le_global_internal tEnd Q.time i))}

end SpaceTimeOptimality.Optimality
