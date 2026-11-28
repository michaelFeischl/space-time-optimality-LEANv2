module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauProjectedLoadOscillation
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal

/-! Temporal error decomposition for the unprojected heat residual in the Radau companion paper,
Theorem 4.2, before estimating the spatial residual at its Radau nodes. -/

public section
open Set MeasureTheory
namespace SpaceTimeOptimality.Optimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
local notation "μs" => volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))

/-- Decompose the actual residual of a degree-k field into derivative data
oscillation, its temporal Radau defect, and its true projected residual
at all physical Radau nodes with the exact positive quadrature weights. -/
theorem TimePartition.norm_residual_le_data_defect_nodal
    (f g : Lp E 2 μs) (hf : HasSlabLoadDerivativeInternal f (I.cut i.castSucc) (I.cut i.succ) g)
    (P : PolynomialModule ℝ E) (hp : ∀ m,j+2<m → P.coeff m=0) :
    let evalLp (Z : PolynomialModule ℝ E) :=
      (heatTemporalPolynomial_eval_memLp_internal Z (I.cut i.castSucc) (I.cut i.succ)).toLp (fun t => PolynomialModule.eval t Z)
    let c := (heatHilbertSlabPolynomial_projection_coefficients_existsUnique_internal (j+2)
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) f).choose
    let F := heatTemporalPolynomial_ofCoeffs (j+2) c
    let rule := I.rightRadauSelectedPhysicalRuleAllInternal i j
    ‖f-evalLp P‖ ≤ 5*Real.sqrt (heatSlabDataOscillationInternal j _ _ (I.cut_strictMono i.castSucc_lt_succ) g) +
      ‖I.radauPolynomialDefectLpInternal i j P‖ +
      Real.sqrt (∑ l,rule.weight l * ‖PolynomialModule.eval (I.rightRadauNode i j l) F -
        PolynomialModule.eval (I.rightRadauNode i j l) P‖^2) := by
  intro L c F rule
  let R (Z : PolynomialModule ℝ E) := (I.radauInterpolantPolynomialInternal i j Z).val
  let N := R F-R P
  have defect : ‖L P-L (R P)‖=‖I.radauPolynomialDefectLpInternal i j P‖ := by
    have eq : μs=volume.restrict (I.slab i) := restrict_Ioo_eq_restrict_Ioc
    have normEq {ν : Measure ℝ} (h : μs=ν) (x : Lp E 2 μs) (y : Lp E 2 ν)
        (same : ⇑x=ᵐ[μs] ⇑y) : ‖x‖=‖y‖ := by subst ν; exact congrArg norm (Lp.ext same)
    apply normEq eq
    filter_upwards [Lp.coeFn_sub (L P) (L (R P)),
      (heatTemporalPolynomial_eval_memLp_internal P _ _).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal (R P) _ _).coeFn_toLp,
      (I.radauPolynomialDefectLpInternal_ae i j P hp).filter_mono (ae_mono eq.le),
      ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=I.cut i.castSucc) (b:=I.cut i.succ))]
        with t hs hv hr hd ht
    have endpt := (I.radauInterpolantPolynomial_characterization_internal i j P).1 ⟨t,Ioo_subset_Ioc_self ht⟩
    exact hs.trans ((congrArg₂ (·-·) hv (hr.trans endpt)).trans (hd (Ioo_subset_Ioc_self ht)).symm)
  have sub : L (R F)-L (R P)=L N := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (L (R F)) (L (R P)),
      (heatTemporalPolynomial_eval_memLp_internal (R F) _ _).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal (R P) _ _).coeFn_toLp,
      (heatTemporalPolynomial_eval_memLp_internal N _ _).coeFn_toLp] with t hs hf' hp' hn
    exact hs.trans ((congrArg₂ (·-·) hf' hp').trans ((map_sub (PolynomialModule.eval t) _ _).symm.trans hn.symm))
  have degree (m : ℕ) (hm : j+1<m) : N.coeff m=0 := by
    change (R F).coeff m-(R P).coeff m=0
    rw [(I.radauInterpolantPolynomialInternal i j F).property m hm,
      (I.radauInterpolantPolynomialInternal i j P).property m hm,sub_self]
  have nodes l : PolynomialModule.eval (rule.node l) N =
      PolynomialModule.eval (I.rightRadauNode i j l) F-PolynomialModule.eval (I.rightRadauNode i j l) P := by
    dsimp only [N,R]
    rw [show rule.node l=I.rightRadauNode i j l from congrFun (I.rightRadauSelectedPhysicalRuleAllInternal_node i j) l,
      map_sub,(I.radauInterpolantPolynomial_characterization_internal i j F).2,
      (I.radauInterpolantPolynomial_characterization_internal i j P).2]
  have eqInt : ‖L N‖^2 = ∫ t in I.cut i.castSucc..I.cut i.succ,‖PolynomialModule.eval t N‖^2 := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le (I.cut_strictMono i.castSucc_lt_succ).le,
      integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [(heatTemporalPolynomial_eval_memLp_internal N _ _).coeFn_toLp] with t he
    exact (real_inner_self_eq_norm_sq _).trans (congrArg (fun z => ‖z‖^2) he)
  have quad := rule.integral_inner_eval N N (j+1) (j+1) degree degree (by omega)
  simp only [real_inner_self_eq_norm_sq,nodes] at quad
  rw [← eqInt] at quad
  rw [← quad,Real.sqrt_sq (norm_nonneg _),← sub,← defect]
  have data := I.norm_sub_radauProjectedLoad_le i j f g hf
  change ‖f-L (R F)‖ ≤ _ at data
  have split := (norm_sub_le_norm_sub_add_norm_sub f (L (R F)) (L P)).trans
    (add_le_add data (norm_sub_le_norm_sub_add_norm_sub (L (R F)) (L (R P)) (L P)))
  rwa [norm_sub_rev (L (R P)) (L P),add_comm _ ‖L P-L (R P)‖,←add_assoc] at split

end SpaceTimeOptimality.Optimality
