module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabPolynomialFunction
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap

/-! The actual-slab `L²` class represented by a vector polynomial function. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- A polynomial function on one actual half-open time slab determines exactly
one `L²` class there, by equality almost everywhere on that same slab. -/
theorem TimePartition.rightRadauSlabPolynomial_existsUnique_lp_internal
    {tEnd : {t : ℝ // 0 < t}} (P : TimePartition tEnd)
    (i : Fin P.slabCount) (j : ℕ)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P.rightRadauSlabPolynomial i j E) :
    ∃! w : Lp E 2 (volume.restrict (P.slab i)),
      ∀ᵐ t ∂(volume.restrict (P.slab i)),
        ∀ ht : t ∈ P.slab i,
          (w : ℝ → E) t = f.val ⟨t, ht⟩ := by
  obtain ⟨q, hq⟩ := f.property
  let w : Lp E 2 (volume.restrict (P.slab i)) :=
    heatPolynomialModule_evalLp_Ioc_internal
      (P.cut i.castSucc) (P.cut i.succ)
      (P.cut_strictMono i.castSucc_lt_succ) q.val
  have hw : (w : ℝ → E) =ᵐ[volume.restrict (P.slab i)]
      (fun t : ℝ => PolynomialModule.eval t q.val) := by
    change ((heatPolynomialModule_eval_memLp_Ioc_internal q.val
      (P.cut i.castSucc) (P.cut i.succ)
      (P.cut_strictMono i.castSucc_lt_succ)).toLp
      (fun t : ℝ => PolynomialModule.eval t q.val) : ℝ → E) =ᵐ[_] _
    exact MemLp.coeFn_toLp _
  have hf : ∀ᵐ t ∂(volume.restrict (P.slab i)),
      ∀ ht : t ∈ P.slab i, (w : ℝ → E) t = f.val ⟨t, ht⟩ := by
    filter_upwards [hw] with t htpoly
    intro ht
    exact htpoly.trans (hq ⟨t, ht⟩).symm
  refine ⟨w, hf, ?_⟩
  intro z hz
  apply Lp.ext
  filter_upwards [hz, hf, ae_restrict_mem (by simp [TimePartition.slab])] with t hzt hwt ht
  exact (hzt ht).trans (hwt ht).symm

end SpaceTimeOptimality.Optimality
