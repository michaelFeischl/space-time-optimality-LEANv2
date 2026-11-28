module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauLegendreHilbertCoefficientInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialTestMomentInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementTimeSlab
import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal

/-! Positive physical Radau sums of Hilbert-valued moment samples and the
additional right-node contribution in the source endpoint estimator. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)

/-- The whole nodal sum costs at most nine times the true squared norm.
The additional right-node sum costs at most (k+1)² times the actual
endpoint-complement energy, including nonpolynomial data. -/
theorem TimePartition.radauNodalMoment_energy_internal
    (g : Lp E 2 (volume.restrict (P.slab i))) (B : PolynomialModule ℝ E)
    (hm : IsHeatTimeMomentOnInternal _ _ (P.cut_strictMono i.castSucc_lt_succ) (j+2) g B) :
    let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
    (∑ l,R.weight l*‖PolynomialModule.eval (R.node l) B‖^2)≤9*‖g‖^2 ∧
    R.weight (Fin.last (j+1))*‖PolynomialModule.eval (P.cut i.succ) B‖^2 ≤
      (((j+2:ℕ):ℝ)+1)^2*‖P.endpointComplementProjection i (j+2) E g‖^2 := by
  intro R
  let a := P.cut i.castSucc
  let b := P.cut i.succ
  let h := P.cut_strictMono i.castSucc_lt_succ
  let L : PolynomialModule ℝ E → Lp E 2 (volume.restrict (P.slab i)) := heatPolynomialModule_evalLp_Ioc_internal (E:=E) a b h
  let A := (P.radauInterpolantPolynomialInternal i j B).val
  let d := P.radauPolynomialDefectLpInternal i j B
  have diff : L B-L A=d := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (L B) (L A),(heatPolynomialModule_eval_memLp_Ioc_internal A a b h).coeFn_toLp,
      (heatPolynomialModule_eval_memLp_Ioc_internal B a b h).coeFn_toLp,
      P.radauPolynomialDefectLpInternal_ae i j B hm.1,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))]
      with t he hA hB hd ht
    have ht' : t∈P.slab i := ht
    have hn := (P.radauInterpolantPolynomial_characterization_internal i j B).1 ⟨t,ht'⟩
    change (L B-L A) t=d t
    rw [he]
    change (L B) t-(L A) t=d t
    exact (congrArg₂ (·-·) hB hA).trans ((congrArg (PolynomialModule.eval t B-·) hn).trans (hd ht').symm)
  have contract : ‖L B‖≤‖g‖ := by
    have orth := hm.2 B hm.1
    change ⟪g-L B,L B⟫_ℝ=0 at orth
    have sq := norm_add_sq_real (g-L B) (L B)
    rw [sub_add_cancel,orth,mul_zero,add_zero] at sq
    exact le_of_sq_le_sq (by linarith only [sq,sq_nonneg ‖g-L B‖]) (norm_nonneg _)
  have hd := P.radauPolynomialDefectLpInternal_norm_le_sharp i j B hm.1
  let k : ℝ := j+2
  have h₀ : 2≤k := by dsimp [k]; linarith [(Nat.cast_nonneg j : (0:ℝ)≤j)]
  have hs : Real.sqrt (4*k/(2*k-1))≤2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,
    (div_le_iff₀ (by linarith : 0<2*k-1)).mpr (by linarith)⟩
  change ‖d‖≤Real.sqrt (4*k/(2*k-1))*‖L B‖ at hd
  have hA : ‖L A‖≤3*‖g‖ := by
    have e : L A=L B-d := by rw [← diff]; abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith only [hd,contract,mul_le_mul_of_nonneg_right hs (norm_nonneg (L B))])
  constructor
  · have deg := (P.radauInterpolantPolynomialInternal i j B).property
    have quad := R.integral_inner_eval A A (j+1) (j+1) deg deg (by omega)
    simp only [real_inner_self_eq_norm_sq] at quad
    have eval (l) : PolynomialModule.eval (R.node l) A=PolynomialModule.eval (R.node l) B := by
      have er := congrFun (P.rightRadauSelectedPhysicalRuleAllInternal_node i j) l
      change R.node l=P.rightRadauNode i j l at er
      rw [er]
      exact (P.radauInterpolantPolynomial_characterization_internal i j B).2 l
    simp only [eval] at quad
    rw [← quad,← oneDimDirichletPolynomial_evalLp_sq_internal a b h A]
    have hsq := pow_le_pow_left₀ (norm_nonneg (L A)) hA 2
    change ‖L A‖^2≤9*‖g‖^2
    nlinarith only [hsq]
  · obtain ⟨q,⟨hq,ho,e⟩,_⟩ := heatEndpointComplementProjection_energy_existsUnique_internal a b h (j+2) g
    have eq := (heatTimeMomentOn_existsUnique_internal a b h (j+2) g).unique
      (show IsHeatTimeMomentOnInternal a b h (j+2) g q from ⟨hq,ho⟩) hm
    subst q
    have hden : 0<(((j+2:ℕ):ℝ)+1)^2 := by positivity
    have hn : 1≤((j+2:ℕ):ℝ)^2 := by push_cast; nlinarith [(Nat.cast_nonneg j : (0:ℝ)≤j),sq_nonneg (j:ℝ)]
    have hweight : R.weight (Fin.last (j+1))≤b-a := by
      rw [show R.weight (Fin.last (j+1))=(b-a)/((j+2:ℕ):ℝ)^2 from R.last_weight]
      exact div_le_self (sub_nonneg.mpr h.le) hn
    apply (mul_le_mul_of_nonneg_right hweight (sq_nonneg _)).trans
    change (b-a)*_≤_*‖heatEndpointComplementProjection E a b h (j+2) g‖^2
    rw [e]
    have cancel : (((j+2:ℕ):ℝ)+1)^2*((b-a)/(((j+2:ℕ):ℝ)+1)^2)=b-a := by field_simp
    nlinarith only [mul_nonneg hden.le (sq_nonneg ‖g-L B‖),congrArg (· * ‖PolynomialModule.eval b B‖^2) cancel]

end SpaceTimeOptimality.Optimality
