module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalStabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectionContinuousLinearMapInternal

/-! The ordinary time-polynomial Radau adjoint used for quasi-best
approximation. Projecting the alternate adjoint onto the unbroken degree-k
polynomials preserves its moments and its uniform L² bound. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace E] in
theorem TimePartition.radauAdjointLocal_open_memLp_internal (ψ : PolynomialModule ℝ E) :
    MemLp (P.radauAdjointLocalInternal i j ψ) 2
      (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))) := by
  rw [heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
  exact P.radauAdjointLocal_memLp_internal i j ψ

/-- The physical L² class of R⋆ψ on the whole parent slab, with k=j+2. -/
noncomputable def TimePartition.radauPolynomialAdjointInternal (ψ : PolynomialModule ℝ E) :
    Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))) :=
  heatHilbertSlabPolynomialProjection_internal (j+2) _ _ (P.cut_strictMono i.castSucc_lt_succ)
    ((P.radauAdjointLocal_open_memLp_internal i j ψ).toLp (P.radauAdjointLocalInternal i j ψ))

/-- The output has a unique vector of k+1 coefficients on the entire slab. -/
theorem TimePartition.radauPolynomialAdjoint_existsUnique_internal (ψ : PolynomialModule ℝ E) :
    ∃! c : Fin ((j+2)+1) → E, heatHilbertSlabPolynomialEvalLp_internal (j+2)
      (P.cut i.castSucc) (P.cut i.succ) c = P.radauPolynomialAdjointInternal i j ψ := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=E) (j+2) _ _ (P.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨c,hc⟩ := S.starProjection_apply_mem ((P.radauAdjointLocal_open_memLp_internal i j ψ).toLp _)
  exact ⟨c,hc,fun d hd => heatHilbertSlabPolynomialEvalLp_injective_internal (j+2) _ _
    (P.cut_strictMono i.castSucc_lt_succ) (hd.trans hc.symm)⟩

/-- The physical degree-only norm bound, including every positive slab length. -/
theorem TimePartition.radauPolynomialAdjoint_norm_le_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    ‖P.radauPolynomialAdjointInternal i j ψ‖ ≤ heatRadauAdjointOperatorBoundInternal j *
      ‖(heatTemporalPolynomial_eval_memLp_internal ψ (P.cut i.castSucc) (P.cut i.succ)).toLp
        (fun t => PolynomialModule.eval t ψ)‖ := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=E) (j+2) _ _ (P.cut_strictMono i.castSucc_lt_succ)
  apply (S.norm_starProjection_apply_le ((P.radauAdjointLocal_open_memLp_internal i j ψ).toLp _)).trans
  have h := P.radauAdjointLocal_L2_norm_le_internal i j ψ hψ
  change ‖(P.radauAdjointLocal_memLp_internal i j ψ).toLp _‖ ≤ _ *
    ‖(heatPolynomialModule_eval_memLp_Ioc_internal ψ _ _ (P.cut_strictMono i.castSucc_lt_succ)).toLp _‖ at h
  simp only [Lp.norm_toLp] at h ⊢
  rw [heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
  simpa only [TimePartition.slab] using h

/-- Testing a projected load against the polynomial adjoint gives the same
value as the full load. A bounded spatial map allows the pivot and energy
pairings to use their respective Hilbert fibers. -/
theorem TimePartition.radauPolynomialAdjoint_projected_load_internal (K : E →L[ℝ] H)
    (ψ : PolynomialModule ℝ E)
    (f : Lp H 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)))) :
    inner ℝ (heatHilbertSlabPolynomialProjection_internal (j+2) _ _ (P.cut_strictMono i.castSucc_lt_succ) f)
      (K.compLp (P.radauPolynomialAdjointInternal i j ψ)) =
    inner ℝ f (K.compLp (P.radauPolynomialAdjointInternal i j ψ)) := by
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=H) (j+2) _ _ (P.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨c,hc,_⟩ := P.radauPolynomialAdjoint_existsUnique_internal i j ψ
  have hm : K.compLp (P.radauPolynomialAdjointInternal i j ψ) ∈ S := by
    rw [← hc,heatHilbertSlabPolynomialEvalLp_compLp_internal]
    exact ⟨_,rfl⟩
  have h := S.starProjection_inner_eq_zero f _ hm
  rw [inner_sub_left,sub_eq_zero] at h
  exact h.symm

end SpaceTimeOptimality.Optimality
