module

public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayPolynomialLoadSpaceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatHilbertSlabPolynomialProjectionInternal

/-! Slabwise temporal polynomial projection preserves pairing with every
global overlay-polynomial test. This is a common-load identity, with no mesh
dependent replacement of the global Bochner classes. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Restriction of the same global Bochner class to the physical open slab. -/
noncomputable def TimePartition.overlayOpenRestrictInternal
    (i : Fin P.slabCount) (u : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))) :=
  ((Lp.memLp u).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)).toLp u

private theorem TimePartition.overlayOpenRestrict_inner_internal
    (i : Fin P.slabCount)
    (u v : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    inner ℝ (P.overlayOpenRestrictInternal i u) (P.overlayOpenRestrictInternal i v) =
      ∫ t in P.cut i.castSucc..P.cut i.succ, inner ℝ (u t) (v t) := by
  rw [L2.inner_def,intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le,
    integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [((Lp.memLp u).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)).coeFn_toLp,
    ((Lp.memLp v).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)).coeFn_toLp]
    with t hu hv
  simp only [TimePartition.overlayOpenRestrictInternal]
  rw [hu,hv]

private theorem TimePartition.overlayOpenRestrict_mem_polynomial_internal
    (k : ℕ) (S : Submodule ℝ E)
    (z : P.overlayPolynomialLoadSpaceInternal k S) (i : Fin P.slabCount) :
    P.overlayOpenRestrictInternal i z.val ∈
      heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) k
        (P.cut i.castSucc) (P.cut i.succ) (P.cut_strictMono i.castSucc_lt_succ) := by
  obtain ⟨c,hc⟩ := (P.overlayPolynomialLoadSpace_mem_iff_internal k S z.val).mp z.property i
  change P.overlayOpenRestrictInternal i z.val ∈
    (heatHilbertSlabPolynomialCoeffEvalLinear_internal (E := E) k
      (P.cut i.castSucc) (P.cut i.succ)).range
  refine ⟨(fun n => (c n).val),?_⟩
  apply Lp.ext
  have hm : volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)) ≤
      volume.restrict (P.slab i) :=
    Measure.restrict_mono_set volume Ioo_subset_Ioc_self
  filter_upwards [((Lp.memLp z.val).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)).coeFn_toLp,
    hc.filter_mono (ae_mono hm),
    (heatTemporalPolynomial_eval_memLp_internal
      (heatTemporalPolynomial_ofCoeffs k (fun n => (c n).val))
        (P.cut i.castSucc) (P.cut i.succ)).coeFn_toLp] with t hlocal hpoly heval
  change (heatHilbertSlabPolynomialEvalLp_internal k (P.cut i.castSucc) (P.cut i.succ)
      (fun n => (c n).val)) t = (P.overlayOpenRestrictInternal i z.val) t
  simp only [heatHilbertSlabPolynomialEvalLp_internal,
    TimePartition.overlayOpenRestrictInternal]
  rw [heval,heatTemporalPolynomial_ofCoeffs_eval,hlocal,hpoly]

/-- If the actual restricted projected load is the degree-k Hilbert
orthoprojection of one common global load on every physical slab, then its
global pairing with every fixed-overlay degree-k test is unchanged. -/
theorem TimePartition.overlayTemporalProjection_pairing_internal
    (k : ℕ) (S : Submodule ℝ E)
    (q g : Lp E 2 (volume.restrict (Ioo 0 T.val)))
    (hq : ∀ i : Fin P.slabCount,
      P.overlayOpenRestrictInternal i q =
        heatHilbertSlabPolynomialProjection_internal k
          (P.cut i.castSucc) (P.cut i.succ)
          (P.cut_strictMono i.castSucc_lt_succ)
          (P.overlayOpenRestrictInternal i g))
    (z : P.overlayPolynomialLoadSpaceInternal k S) :
    inner ℝ q z.val = inner ℝ g z.val := by
  have hlocal (i : Fin P.slabCount) :
      inner ℝ (P.overlayOpenRestrictInternal i q) (P.overlayOpenRestrictInternal i z.val) =
        inner ℝ (P.overlayOpenRestrictInternal i g) (P.overlayOpenRestrictInternal i z.val) := by
    let V := heatHilbertSlabPolynomialClosedSubmodule_internal (E := E) k
      (P.cut i.castSucc) (P.cut i.succ) (P.cut_strictMono i.castSucc_lt_succ)
    have hz : P.overlayOpenRestrictInternal i z.val ∈ V :=
      P.overlayOpenRestrict_mem_polynomial_internal k S z i
    rw [hq i]
    change inner ℝ (V.starProjection (P.overlayOpenRestrictInternal i g))
      (P.overlayOpenRestrictInternal i z.val) = _
    rw [Submodule.inner_starProjection_left_eq_right,
      V.starProjection_eq_self_iff.mpr hz]
  have hsum (u : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
      (∑ i : Fin P.slabCount,
        inner ℝ (P.overlayOpenRestrictInternal i u) (P.overlayOpenRestrictInternal i z.val)) =
        inner ℝ u z.val := by
    simp_rw [P.overlayOpenRestrict_inner_internal]
    exact P.sum_slab_inner_of_ae_internal u z.val (fun _ => u) (fun _ => z.val)
      (fun _ => Filter.EventuallyEq.rfl) (fun _ => Filter.EventuallyEq.rfl)
  rw [← hsum q,← hsum g]
  exact Finset.sum_congr rfl (fun i _ => hlocal i)

end SpaceTimeOptimality.Optimality
