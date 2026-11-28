module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimOverlayCommonLoadEquationInternal

/-! A projected full-dual load restricts into the physical overlay
polynomial space and reproduces the common load's polynomial moments. -/

public section

open Set Filter MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {s : ℝ // 0<s}} (P : TimePartition T) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (S : Submodule ℝ V) [CompleteSpace S]

/-- The two existing physical open-slab restriction constructions
represent exactly the same Bochner class. -/
theorem TimePartition.overlayOpenRestrict_eq_subinterval_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (i : Fin P.slabCount) (hlo : 0≤P.cut i.castSucc) (hhi : P.cut i.succ≤T.val)
    (q : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    P.overlayOpenRestrictInternal i q=heatSubintervalL2RestrictInternal hlo hhi q := by
  apply Lp.ext
  exact (((Lp.memLp q).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)).coeFn_toLp).trans
    (heatSubintervalL2RestrictInternal_ae hlo hhi q).symm

/-- The coefficient vectors of the full-dual slab projections map into
the spatial overlay under its actual elliptic inverse. Its time pairing
with every overlay polynomial test equals that of the common load. -/
theorem TimePartition.overlayRiesz_projectedLoad_internal (k : ℕ) :
    letI := heatDualRieszInnerInternal V
    ∀ d g : Lp (StrongDual ℝ V) 2 (volume.restrict (Ioo 0 T.val)),
    (∀ i, P.overlayOpenRestrictInternal i d=heatHilbertSlabPolynomialProjection_internal k
      (P.cut i.castSucc) (P.cut i.succ) (P.cut_strictMono i.castSucc_lt_succ) (P.overlayOpenRestrictInternal i g)) →
    let R := heatOverlayLoadRieszInternal S
    R.compLp d∈P.overlayPolynomialLoadSpaceInternal k S ∧
      ∀ z : P.overlayPolynomialLoadSpaceInternal k S,inner ℝ (R.compLp d) z.val=inner ℝ (R.compLp g) z.val := by
  let := heatDualRieszInnerInternal V
  intro d g hp R
  constructor
  · apply (P.overlayPolynomialLoadSpace_mem_iff_internal k S _).mpr
    intro i
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
    let U := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=StrongDual ℝ V) k a b hab
    have hproj : P.overlayOpenRestrictInternal i d∈U := (hp i).symm ▸ U.starProjection_apply_mem _
    obtain ⟨c,hc⟩ := (show P.overlayOpenRestrictInternal i d∈(heatHilbertSlabPolynomialCoeffEvalLinear_internal (E:=StrongDual ℝ V) k a b).range from hproj)
    change heatHilbertSlabPolynomialEvalLp_internal k a b c=P.overlayOpenRestrictInternal i d at hc
    have hm := heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs k c) a b
    have hd : d =ᶠ[ae (volume.restrict (P.slab i))] fun t => ∑ j : Fin (k+1), t^j.val • c j := by
      rw [←heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
      have hv : ⇑(P.overlayOpenRestrictInternal i d) =ᵐ[volume.restrict (Ioo a b)] d :=
        ((Lp.memLp d).mono_measure (heatTimeSlabMeasure_le_global_internal T P i)).coeFn_toLp
      rw [←hc] at hv
      refine hv.symm.trans ?_
      exact hm.coeFn_toLp.trans (.of_forall fun t => heatTemporalPolynomial_ofCoeffs_eval k c t)
    refine ⟨fun j => ⟨R (c j),heatOverlayLoadRiesz_mem_internal S _⟩,?_⟩
    filter_upwards [(R.coeFn_compLp d).filter_mono (ae_mono (P.radauAdjoint_slab_measure_le_global_internal i)),hd] with t hR ht
    rw [hR,ht,map_sum]
    exact Finset.sum_congr rfl fun j _ => R.map_smul _ _
  · apply P.overlayTemporalProjection_pairing_internal k S
    intro i
    rw [P.overlayOpenRestrict_compLp_internal i R d,P.overlayOpenRestrict_compLp_internal i R g]
    exact (congrArg R.compLp (hp i)).trans
      (heatOverlayLoadRiesz_timeProjection_internal S k _ _ (P.cut_strictMono i.castSucc_lt_succ) (P.overlayOpenRestrictInternal i g)).symm

/-- A fixed common shift cancels before applying the contractive spatial
restriction, so differences of restricted projected data have unit bound. -/
theorem heatOverlayLoadRiesz_shiftedDiff_norm_le_internal {μ : Measure ℝ}
    (d₁ d₂ G : Lp (StrongDual ℝ V) 2 μ) :
    let R := heatOverlayLoadRieszInternal S
    ‖R.compLp (d₂-G)-R.compLp (d₁-G)‖≤‖d₂-d₁‖ := by
  intro R
  have h : (d₂-G)-(d₁-G)=d₂-d₁ := by abel
  change ‖(R.compLpL 2 μ) (d₂-G)-(R.compLpL 2 μ) (d₁-G)‖≤_
  rw [←map_sub,h]
  exact heatOverlayLoadRiesz_time_norm_le_internal S _

end SpaceTimeOptimality.Optimality
