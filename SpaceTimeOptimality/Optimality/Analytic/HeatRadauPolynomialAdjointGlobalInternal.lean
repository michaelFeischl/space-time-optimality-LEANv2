module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointPairingInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSlabPairingAssemblyInternal

/-! Global L² assembly and a mesh-independent bound for the true polynomial
Radau adjoint. The time polynomial may change across slab boundaries. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem slab_norm_integral (i : Fin P.slabCount)
    (u : Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ)))) :
    ‖u‖^2 = ∫ t in P.cut i.castSucc..P.cut i.succ, ‖u t‖^2 := by
  rw [← real_inner_self_eq_norm_sq u,L2.inner_def,
    intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun t => real_inner_self_eq_norm_sq (u t)))

/-- The global norm bound and unique physical representative of the adjoint
on every mesh. The input can be any global ordinary polynomial test with its
prescribed local restrictions. -/
theorem TimePartition.radauPolynomialAdjoint_global_internal (j : ℕ)
    (u : Lp E 2 (volume.restrict (Ioo 0 T.val))) (ψ : Fin P.slabCount → PolynomialModule ℝ E)
    (hψ : ∀ i n, j+1<n → (ψ i).coeff n=0)
    (hu : ∀ i, ⇑u =ᵐ[volume.restrict (P.slab i)] fun t => PolynomialModule.eval t (ψ i)) :
    ∃! v : Lp E 2 (volume.restrict (Ioo 0 T.val)),
      (∀ i, ⇑v =ᵐ[volume.restrict (P.slab i)] ⇑(P.radauPolynomialAdjointInternal i j (ψ i))) ∧
      ‖v‖ ≤ heatRadauAdjointOperatorBoundInternal j*‖u‖ := by
  let A (i) := P.radauPolynomialAdjointInternal i j (ψ i)
  have hA (i) : MemLp (A i) 2 (volume.restrict (P.slab i)) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
    exact Lp.memLp _
  obtain ⟨v,hv,hunique⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T P (fun i => (hA i).toLp _)
  have hvA (i) : ⇑v =ᵐ[volume.restrict (P.slab i)] ⇑(A i) := (MemLp.toLp_eq_toLp_iff ..).mp (hv i)
  refine ⟨v,⟨hvA,?_⟩,fun z hz => hunique z (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr (hz.1 i))⟩
  let C := heatRadauAdjointOperatorBoundInternal j
  have hC := (heatRadauAdjointOperatorBoundInternal_pos j).le
  let F (i) := (heatTemporalPolynomial_eval_memLp_internal (ψ i) (P.cut i.castSucc) (P.cut i.succ)).toLp (fun t => PolynomialModule.eval t (ψ i))
  have huF (i) : ⇑u =ᵐ[volume.restrict (P.slab i)] ⇑(F i) := by
    apply (hu i).trans
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
    exact (heatTemporalPolynomial_eval_memLp_internal (ψ i) _ _).coeFn_toLp.symm
  have hsum (z : Lp E 2 (volume.restrict (Ioo 0 T.val)))
      (f : (i : Fin P.slabCount) → Lp E 2 (volume.restrict (Ioo (P.cut i.castSucc) (P.cut i.succ))))
      (hz : ∀ i, ⇑z =ᵐ[volume.restrict (P.slab i)] ⇑(f i)) : (∑ i, ‖f i‖^2)=‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq z,← P.sum_slab_inner_of_ae_internal z z (fun i => f i) (fun i => f i) hz hz]
    simp_rw [real_inner_self_eq_norm_sq]
    exact Finset.sum_congr rfl fun i _ => slab_norm_integral P i (f i)
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow,← hsum v A hvA,← hsum u F huF,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (P.radauPolynomialAdjoint_norm_le_internal i j (ψ i) (hψ i)) 2

end SpaceTimeOptimality.Optimality
