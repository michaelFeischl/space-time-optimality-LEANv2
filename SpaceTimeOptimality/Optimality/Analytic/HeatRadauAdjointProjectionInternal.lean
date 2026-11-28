module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalInjectiveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal

/-! The physical temporal L² projection of an alternate Radau test is its
original ordinary test, as in the manuscript's adjoint projection identity. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projection of the actual alternate test to the full degree-(k−1)
Bochner polynomial space returns the ordinary test exactly. The projection
uses the model's open-slab measure, equal to the half-open physical measure. -/
theorem TimePartition.radauAdjointLocal_projection_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let hΦ : MemLp (P.radauAdjointLocalInternal i j ψ) 2 (volume.restrict (Ioo a b)) := by
      rw [heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
      exact P.radauAdjointLocal_memLp_internal i j ψ
    heatHilbertSlabPolynomialProjection_internal (j+1) a b (P.cut_strictMono i.castSucc_lt_succ)
      (hΦ.toLp (P.radauAdjointLocalInternal i j ψ)) =
      (heatTemporalPolynomial_eval_memLp_internal ψ a b).toLp (fun t => PolynomialModule.eval t ψ) := by
  intro a b hΦ
  let O := (heatTemporalPolynomial_eval_memLp_internal ψ a b).toLp (fun t => PolynomialModule.eval t ψ)
  let A := hΦ.toLp (P.radauAdjointLocalInternal i j ψ)
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=E) (j+1) a b (P.cut_strictMono i.castSucc_lt_succ)
  let C : Fin ((j+1)+1) → E := fun l => ψ.coeff l.val
  have hC : heatTemporalPolynomial_ofCoeffs (j+1) C=ψ := by
    apply PolynomialModule.ext
    ext n
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hn : n<(j+1)+1
    · rw [dif_pos hn]
    · rw [dif_neg hn,hψ n (by omega)]
  have hmem : O∈S := by
    refine ⟨C,?_⟩
    apply Lp.ext
    have hl := (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs (j+1) C) a b).coeFn_toLp
    have hr := (heatTemporalPolynomial_eval_memLp_internal ψ a b).coeFn_toLp
    exact hl.trans (Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun t => congrArg (PolynomialModule.eval t) hC)) hr.symm)
  change S.starProjection A=O
  apply S.eq_starProjection_of_mem_of_inner_eq_zero hmem
  intro y hy
  obtain ⟨c,hc⟩ := hy
  let W := heatTemporalPolynomial_ofCoeffs (j+1) c
  have hW (n) (hn:j+1<n) : W.coeff n=0 := by
    simp only [W,heatTemporalPolynomial_ofCoeffs_coeff,dif_neg (by omega : ¬n<(j+1)+1)]
  have hw := P.radauAdjointLocal_integral_internal i j (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)
    W ψ (fun n hn => hW n (by omega)) hψ
  change (∫ t in a..b, inner ℝ (PolynomialModule.eval t (P.radauInterpolantPolynomialInternal i j W).val) (PolynomialModule.eval t ψ))=
    ∫ t in a..b, inner ℝ (PolynomialModule.eval t W) (P.radauAdjointLocalInternal i j ψ t) at hw
  rw [P.radauInterpolantPolynomial_fixed_low_internal i j W hW] at hw
  have rep : (y : ℝ → E)=ᵐ[volume.restrict (Ioo a b)] fun t => PolynomialModule.eval t W := by
    rw [← hc]; exact (heatTemporalPolynomial_eval_memLp_internal W a b).coeFn_toLp
  have integral (v : Lp E 2 (volume.restrict (Ioo a b))) (f : ℝ → E)
      (he : (v : ℝ → E)=ᵐ[volume.restrict (Ioo a b)] f) :
      inner ℝ v y=∫ t in a..b, inner ℝ (PolynomialModule.eval t W) (f t) := by
    rw [real_inner_comm y v,L2.inner_def,intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [rep,he] with t ht hs
    rw [ht,hs]
  rw [inner_sub_left,integral A _ hΦ.coeFn_toLp,integral O _ (heatTemporalPolynomial_eval_memLp_internal ψ a b).coeFn_toLp,
    hw,sub_self]

end SpaceTimeOptimality.Optimality
