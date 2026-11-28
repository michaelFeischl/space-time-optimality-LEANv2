module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalLinearityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalPairingInternal

/-! The alternate Radau test determines its ordinary polynomial uniquely,
already as an almost-everywhere equivalence class on a single slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The selected physical interpolant reproduces its entire input at all
times whenever its polynomial degree is below the number of selected nodes. -/
theorem TimePartition.radauInterpolantPolynomial_fixed_low_internal (F : PolynomialModule ℝ E)
    (hF : ∀ n, j+1<n → F.coeff n=0) : (P.radauInterpolantPolynomialInternal i j F).val=F := by
  apply heatPolynomialModule_eq_of_fin_nodes_internal (P.rightRadauNode i j)
    (P.rightRadauNode_injective i j) _ F _ _ (P.radauInterpolantPolynomial_characterization_internal i j F).2
  · intro n hn; exact (P.radauInterpolantPolynomialInternal i j F).property n (by omega)
  · intro n hn; exact hF n (by omega)

/-- The kernel of the actual local adjoint on its nominal test degree is zero. -/
theorem TimePartition.radauAdjointLocal_eq_zero_of_ae_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0)
    (he : P.radauAdjointLocalInternal i j ψ =ᵐ[volume.restrict (P.slab i)] 0) : ψ=0 := by
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
  let V := heatPolynomialModule_evalLp_Ioc_internal a b hab ψ
  let ev (t : ℝ) := PolynomialModule.eval t ψ
  have hm := P.radauAdjointLocal_integral_internal i j (ContinuousLinearMap.id ℝ E) (ContinuousLinearMap.id ℝ E)
    ψ ψ (fun n hn => hψ n (by omega)) hψ
  change (∫ t in a..b, inner ℝ (PolynomialModule.eval t (P.radauInterpolantPolynomialInternal i j ψ).val) (ev t))=
    ∫ t in a..b, inner ℝ (ev t) (P.radauAdjointLocalInternal i j ψ t) at hm
  rw [P.radauInterpolantPolynomial_fixed_low_internal i j ψ hψ,intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_of_le hab.le] at hm
  have h0 : (∫ t in Ioc a b, inner ℝ (ev t) (P.radauAdjointLocalInternal i j ψ t))=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [he] with t ht
    rw [ht]; exact inner_zero_right _
  have hV : V=0 := by
    apply norm_eq_zero.mp
    have hsq : ‖V‖^2=0 := by
      rw [← real_inner_self_eq_norm_sq V,L2.inner_def]
      apply Eq.trans _ (hm.trans h0)
      apply integral_congr_ae
      filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal ψ a b hab).coeFn_toLp] with t ht
      change V t=ev t at ht
      rw [ht]
    nlinarith
  apply heatPolynomialModule_eq_of_ae_eqOn_Ioc_internal ψ 0 a b hab
  have h := (heatPolynomialModule_eval_memLp_Ioc_internal ψ a b hab).coeFn_toLp
  change ⇑V =ᵐ[volume.restrict (Ioc a b)] ev at h
  rw [hV] at h
  filter_upwards [h,Lp.coeFn_zero E 2 (volume.restrict (Ioc a b))] with t ht hzero
  exact ht.symm.trans (hzero.trans (map_zero _).symm)

/-- Equality of the alternate L² functions determines both ordinary polynomial
representatives in the full degree-(k−1) test space. -/
theorem TimePartition.radauAdjointLocal_eq_of_ae_internal (ψ χ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) (hχ : ∀ n, j+1<n → χ.coeff n=0)
    (he : P.radauAdjointLocalInternal i j ψ =ᵐ[volume.restrict (P.slab i)] P.radauAdjointLocalInternal i j χ) :
    ψ=χ := by
  apply sub_eq_zero.mp
  apply P.radauAdjointLocal_eq_zero_of_ae_internal i j (ψ-χ)
  · intro n hn
    change ψ.coeff n-χ.coeff n=0
    rw [hψ n hn,hχ n hn,sub_zero]
  · have eqSub := (P.radauAdjointLinearInternal (E:=E) i j).map_sub ψ χ
    change P.radauAdjointLocalInternal i j (ψ-χ)=P.radauAdjointLocalInternal i j ψ-P.radauAdjointLocalInternal i j χ at eqSub
    rw [eqSub]
    filter_upwards [he] with t h
    exact sub_eq_zero.mpr h

end SpaceTimeOptimality.Optimality
