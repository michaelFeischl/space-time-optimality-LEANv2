module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauLegendreHilbertCoefficientInternal

/-! The outgoing adjoint correction scales with the true slab length and
the highest Hilbert-valued coefficient of the input polynomial. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The outgoing defect of interpolation on the interior nodes is exactly
the monic interior-node product at the right endpoint times the top coefficient. -/
theorem TimePartition.radauAdjointCorrection_product_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
    P.radauAdjointCorrectionInternal i j ψ =
      (∏ l : Fin (j+1), (P.cut i.succ-R.node l.castSucc)) • ψ.coeff (j+1) := by
  intro R
  let r (l : Fin (j+1)) := R.node l.castSucc
  let B : ℝ[X] := ∏ l, (X-C (r l))
  let D := B • PolynomialModule.single ℝ 0 (ψ.coeff (j+1))
  have hB : B.natDegree=j+1 := by simp only [B,natDegree_finsetProd_X_sub_C_eq_card,Finset.card_fin]
  have hmon : B.Monic := monic_prod_X_sub_C r _
  have htop : B.coeff (j+1)=1 := hB ▸ hmon.coeff_natDegree
  have hev (t : ℝ) : B.eval t=∏ l, (t-r l) := by simp only [B,eval_prod,eval_sub,eval_X,eval_C]
  have hD (n : ℕ) : D.coeff n=B.coeff n • ψ.coeff (j+1) := by
    simp only [D,PolynomialModule.smul_single_apply,Nat.zero_le,ite_true,Nat.sub_zero]
  have hdeg (n : ℕ) (hn : j+1≤n) : (ψ-D).coeff n=0 := by
    change ψ.coeff n-D.coeff n=0
    rw [hD]
    rcases hn.eq_or_lt with he | hl
    · subst n; rw [htop,one_smul,sub_self]
    · rw [hψ n hl,coeff_eq_zero_of_natDegree_lt (hB.trans_lt hl),zero_smul,sub_zero]
  have hval (l) : PolynomialModule.eval (r l) (ψ-D)=PolynomialModule.eval (r l) ψ := by
    have hz : B.eval (r l)=0 := by rw [hev]; exact Finset.prod_eq_zero (Finset.mem_univ l) (sub_self _)
    simp [D,PolynomialModule.eval_smul,hz]
  have he := (P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).2 ⟨ψ-D,hdeg⟩ hval
  have hw := congrArg Subtype.val he
  unfold TimePartition.radauAdjointCorrectionInternal
  rw [← hw]
  simp only [map_sub,sub_sub_cancel,D,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul,hev,r]

/-- Every endpoint factor in the nodal product lies within the slab length.
The resulting bound is independent of the positions of the interior nodes. -/
theorem TimePartition.radauAdjointCorrection_norm_le_coefficient_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    ‖P.radauAdjointCorrectionInternal i j ψ‖ ≤ P.slabLength i^(j+1)*‖ψ.coeff (j+1)‖ := by
  let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
  let b := P.cut i.succ
  let a := P.cut i.castSucc
  have lo (l : Fin (j+1)) : a≤R.node l.castSucc :=
    R.first_gt_left.le.trans (R.strictMono_node.monotone (Fin.zero_le _))
  have hi (l : Fin (j+1)) : R.node l.castSucc≤b :=
    (R.strictMono_node.monotone (Fin.le_last _)).trans_eq R.last_eq_right
  rw [P.radauAdjointCorrection_product_internal i j ψ hψ,norm_smul,Real.norm_eq_abs]
  have hp : 0≤∏ l : Fin (j+1), (b-R.node l.castSucc) := Finset.prod_nonneg (fun l _ => sub_nonneg.mpr (hi l))
  rw [abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ ∏ _l : Fin (j+1), (b-a)  := Finset.prod_le_prod₀ (fun l _ => sub_nonneg.mpr (hi l))
      (fun l _ => sub_le_sub_left (lo l) b)
    _ = _ := by simp [TimePartition.slabLength,a,b]

/-- The scaled endpoint correction is bounded in any real Hilbert fiber
by a constant depending only on the polynomial degree. -/
theorem TimePartition.radauAdjointCorrection_scaled_le_internal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ψ : PolynomialModule ℝ H)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    Real.sqrt (P.slabLength i)*‖P.radauAdjointCorrectionInternal i j ψ‖ ≤
      (((j+1)+(j+1)).choose (j+1):ℝ)*Real.sqrt (2*((j+1:ℕ):ℝ)+1)*
        ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (P.cut_strictMono i.castSucc_lt_succ) ψ‖ := by
  let h := P.slabLength i
  let n := j+1
  let c : ℝ := (n+n).choose n
  let z : ℝ := 2*(n:ℝ)+1
  let e := ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (P.cut_strictMono i.castSucc_lt_succ) ψ‖
  have hn : 0<n := Nat.succ_pos _
  have hc : 0<c := by dsimp [c]; exact_mod_cast Nat.choose_pos (Nat.le_add_right n n)
  have hz : 0<z := by dsimp [z]; positivity
  have hh : 0<h := P.slabLength_pos i
  have hx := heatRadauHilbertLeadingCoefficient_physical_internal _ _ (P.cut_strictMono i.castSucc_lt_succ) n hn ψ hψ
  change h*((‖ψ.coeff n‖*h^n/c)^2/z)≤e^2 at hx
  change Real.sqrt h*‖P.radauAdjointCorrectionInternal i j ψ‖ ≤ c*Real.sqrt z*e
  have hscale : Real.sqrt h*(h^n*‖ψ.coeff n‖)≤c*Real.sqrt z*e := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg _)) (norm_nonneg _))
    change (Real.sqrt h*(h^n*‖ψ.coeff n‖))^2≤(c*Real.sqrt z*e)^2
    simp only [mul_pow,Real.sq_sqrt hh.le,Real.sq_sqrt hz.le]
    calc
      _ = (c^2*z)*(h*((‖ψ.coeff n‖*h^n/c)^2/z)) := by field_simp [hc.ne',hz.ne'] <;> ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_left hx; positivity
  exact (mul_le_mul_of_nonneg_left (P.radauAdjointCorrection_norm_le_coefficient_internal i j ψ hψ) (Real.sqrt_nonneg _)).trans hscale

end SpaceTimeOptimality.Optimality
