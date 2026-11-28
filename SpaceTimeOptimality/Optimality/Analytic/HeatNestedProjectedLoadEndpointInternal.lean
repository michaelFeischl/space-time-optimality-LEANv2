module

public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayTemporalProjectionPairingInternal

/-! The change of projected Bochner data across nested time partitions
is bounded by the original coarse best-approximation residual. The
spatial Hilbert fiber may be infinite dimensional. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Actual slabwise projections give global broken time polynomials with
coefficients in the entire Hilbert fiber. -/
theorem TimePartition.overlayProjectedLoad_mem_top_internal (k : ℕ) (q g : Lp E 2 μT)
    (hq : ∀ i, P.overlayOpenRestrictInternal i q = heatHilbertSlabPolynomialProjection_internal k
      _ _ (P.cut_strictMono i.castSucc_lt_succ) (P.overlayOpenRestrictInternal i g)) :
    q∈P.overlayPolynomialLoadSpaceInternal k (⊤ : Submodule ℝ E) := by
  apply (P.overlayPolynomialLoadSpace_mem_iff_internal k ⊤ q).mpr
  intro i
  let K := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=E) k _ _ (P.cut_strictMono i.castSucc_lt_succ)
  have hmem : P.overlayOpenRestrictInternal i q ∈ K := by
    rw [hq i]
    exact K.starProjection_apply_mem _
  obtain ⟨c,hc⟩ := hmem
  refine ⟨fun n => ⟨c n,Submodule.mem_top⟩,?_⟩
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
  have hlocal : ⇑(P.overlayOpenRestrictInternal i q) =ᵐ[volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))] q := MemLp.coeFn_toLp _
  have hpoly : ⇑(heatHilbertSlabPolynomialEvalLp_internal k (P.cut i.castSucc) (P.cut i.succ) c) =ᵐ[_]
      fun t => PolynomialModule.eval t (heatTemporalPolynomial_ofCoeffs k c) := MemLp.coeFn_toLp _
  change heatHilbertSlabPolynomialEvalLp_internal k _ _ c=P.overlayOpenRestrictInternal i q at hc
  rw [hc] at hpoly
  exact (hlocal.symm.trans hpoly).trans (Filter.Eventually.of_forall (heatTemporalPolynomial_ofCoeffs_eval k c))

/-- Endpoint data increment for nested physical slabs, with constant one.
The same original forcing is projected on the two time partitions. -/
theorem TimePartition.projectedLoad_endpoint_distance_internal (U : TimePartition T) (k : ℕ)
    (href : ∀ i : Fin U.slabCount, ∃ j, U.slab i ⊆ P.slab j)
    (q q' g : Lp E 2 μT)
    (hq : ∀ i, P.overlayOpenRestrictInternal i q = heatHilbertSlabPolynomialProjection_internal k
      _ _ (P.cut_strictMono i.castSucc_lt_succ) (P.overlayOpenRestrictInternal i g))
    (hq' : ∀ i, U.overlayOpenRestrictInternal i q' = heatHilbertSlabPolynomialProjection_internal k
      _ _ (U.cut_strictMono i.castSucc_lt_succ) (U.overlayOpenRestrictInternal i g)) :
    ‖q'-q‖ ≤ ‖g-q‖ := by
  let G := U.overlayPolynomialLoadSpaceInternal k (⊤ : Submodule ℝ E)
  have hc : q∈G := P.overlayPolynomialLoadSpace_mono_internal k ⊤ U href (P.overlayProjectedLoad_mem_top_internal k q g hq)
  have hf : q'∈G := U.overlayProjectedLoad_mem_top_internal k q' g hq'
  let e : G := ⟨q'-q,G.sub_mem hf hc⟩
  have hv := U.overlayTemporalProjection_pairing_internal k (⊤ : Submodule ℝ E) q' g hq' e
  change inner ℝ q' (q'-q)=inner ℝ g (q'-q) at hv
  have h : inner ℝ (g-q) (q'-q)=‖q'-q‖^2 := by
    rw [inner_sub_left,← hv,← inner_sub_left,real_inner_self_eq_norm_sq]
  have hle := real_inner_le_norm (g-q) (q'-q)
  rw [h] at hle
  nlinarith only [hle,norm_nonneg (q'-q),norm_nonneg (g-q)]

end SpaceTimeOptimality.Optimality
