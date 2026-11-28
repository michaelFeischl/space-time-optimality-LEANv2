module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocInternal
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Exact physical adjoint pairing for the chosen alternate Radau test,
also after applying the spatial gradient or the pivot map. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E Z H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The piecewise adjoint test defines a genuine L² class on the whole physical slab. -/
theorem TimePartition.radauAdjointLocal_memLp_internal (ψ : PolynomialModule ℝ E) :
    MemLp (P.radauAdjointLocalInternal i j ψ) 2 (volume.restrict (P.slab i)) := by
  let d := P.radauAdjointCorrectionInternal i j ψ
  let Φ := P.radauAdjointEndpointInternal i ⟨j+2,by omega⟩
  let M := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  exact (heatPolynomialModule_eval_memLp_Ioc_internal (P.radauAdjointInteriorPolynomialInternal i j ψ).val
    _ _ (P.cut_strictMono i.castSucc_lt_succ)).add (M.comp_memLp' Φ.memLp)

/-- Simultaneous physical adjoint identity for the pivot and gradient pairings.
The fiber maps may differ. Instantiating them by the same spatial gradient
gives the gradient identity, and the Riesz map covers the dual-valued load. -/
theorem TimePartition.radauAdjointLocal_integral_internal (L : E →L[ℝ] H) (K : Z →L[ℝ] H)
    (F : PolynomialModule ℝ E) (ψ : PolynomialModule ℝ Z)
    (hF : ∀ n, j+2<n → F.coeff n=0) (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    let G := (P.radauInterpolantPolynomialInternal i j F).val
    (∫ t in P.cut i.castSucc..P.cut i.succ, inner ℝ (L (PolynomialModule.eval t G)) (K (PolynomialModule.eval t ψ))) =
      ∫ t in P.cut i.castSucc..P.cut i.succ, inner ℝ (L (PolynomialModule.eval t F)) (K (P.radauAdjointLocalInternal i j ψ t)) := by
  intro G
  let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
  let Φ := P.radauAdjointEndpointInternal i ⟨j+2,by omega⟩
  let W := (P.radauAdjointInteriorPolynomialInternal i j ψ).val
  let d := P.radauAdjointCorrectionInternal i j ψ
  let D := ((innerSL ℝ (K d)).comp L).toLinearMap
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
  let ev (A : PolynomialModule ℝ E) (t : ℝ) := L (PolynomialModule.eval t A)
  let w (t : ℝ) := K (PolynomialModule.eval t W)
  have contEv (A : PolynomialModule ℝ E) : Continuous (ev A) :=
    L.continuous.comp (heatTemporalPolynomial_eval_continuous_internal A)
  have contW : Continuous w := K.continuous.comp (heatTemporalPolynomial_eval_continuous_internal W)
  have evalD (t : ℝ) (A : PolynomialModule ℝ E) :
      D (PolynomialModule.eval t A)=inner ℝ (ev A t) (K d) := real_inner_comm .. 
  have quad (A : PolynomialModule ℝ E) (hA : ∀ n, j+2<n → A.coeff n=0) :
      (∫ t in a..b, inner ℝ (ev A t) (w t)) = ∑ l, R.weight l * inner ℝ (ev A (R.node l)) (w (R.node l)) := by
    let A' := PolynomialModule.map ℝ L.toLinearMap A
    let W' := PolynomialModule.map ℝ K.toLinearMap W
    have ha' (n) (hn : j+2<n) : A'.coeff n=0 := by change L (A.coeff n)=0; rw [hA n hn,map_zero]
    have hw' (n) (hn : j<n) : W'.coeff n=0 := by
      change K (W.coeff n)=0
      rw [(P.radauAdjointInteriorPolynomialInternal i j ψ).property n (by omega),map_zero]
    have haE (t : ℝ) : PolynomialModule.eval t A'=ev A t := PolynomialModule.eval_map ℝ L.toLinearMap A t
    have hwE (t : ℝ) : PolynomialModule.eval t W'=w t := PolynomialModule.eval_map ℝ K.toLinearMap W t
    simpa only [haE,hwE] using R.integral_inner_eval A' W' (j+2) j ha' hw' (by omega)
  have hG (n) (hn : j+2<n) : G.coeff n=0 := (P.radauInterpolantPolynomialInternal i j F).property n (by omega)
  have hwEq : (∫ t in a..b, inner ℝ (ev G t) (w t))=∫ t in a..b, inner ℝ (ev F t) (w t) := by
    rw [quad G hG,quad F hF]
    apply Finset.sum_congr rfl
    intro l _
    have hn := (P.radauInterpolantPolynomial_characterization_internal i j F).2 l
    rw [← P.rightRadauSelectedPhysicalRuleAllInternal_node i j] at hn
    exact congrArg (fun z => R.weight l * inner ℝ (L z) (w (R.node l))) hn
  have hEnd := (P.radauAdjointEndpointCardinal_identity_internal i j D F hF).2
  simp_rw [evalD] at hEnd
  have intD : IntervalIntegrable (fun t => inner ℝ (ev F t) (K d)*Φ.value t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    have hMem : MemLp (fun t => inner ℝ (ev F t) (K d)) 2 (volume.restrict (Ioc a b)) := by
      let M := (innerSL ℝ (K d)).comp L
      have hm := M.comp_memLp' (heatPolynomialModule_eval_memLp_Ioc_internal F a b hab)
      apply hm.ae_eq
      exact Filter.Eventually.of_forall (fun t => evalD t F)
    exact hMem.integrable_mul Φ.memLp
  have htest (t : ℝ) :
      inner ℝ (ev G t) (K (PolynomialModule.eval t ψ)) =
        inner ℝ (ev G t) (w t)+inner ℝ (ev G t) (K d)*R.endpointCardinalInternal.eval t := by
    rw [P.radauAdjointLocal_decompose_internal i j ψ hψ t,map_add,map_smul,inner_add_right,real_inner_smul_right]
    exact congrArg (_+·) (mul_comm ..)
  have hAlt (t : ℝ) :
      inner ℝ (ev F t) (K (P.radauAdjointLocalInternal i j ψ t)) =
        inner ℝ (ev F t) (w t)+inner ℝ (ev F t) (K d)*Φ.value t := by
    rw [TimePartition.radauAdjointLocalInternal,map_add,map_smul,inner_add_right,real_inner_smul_right]
    exact congrArg (_+·) (mul_comm ..)
  change (∫ t in a..b, inner ℝ (ev G t) (K (PolynomialModule.eval t ψ))) = ∫ t in a..b, inner ℝ (ev F t) (K (P.radauAdjointLocalInternal i j ψ t))
  simp_rw [htest,hAlt]
  have ic : IntervalIntegrable (fun t => inner ℝ (ev G t) (K d)*R.endpointCardinalInternal.eval t) volume a b :=
    (((contEv G).inner (continuous_const (y:=K d))).mul R.endpointCardinalInternal.continuous).intervalIntegrable ..
  rw [intervalIntegral.integral_add (((contEv G).inner contW).intervalIntegrable ..) ic,
      intervalIntegral.integral_add (((contEv F).inner contW).intervalIntegrable ..) intD]
  exact congrArg₂ (·+·) hwEq hEnd

end SpaceTimeOptimality.Optimality
