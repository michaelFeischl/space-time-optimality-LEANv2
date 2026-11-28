module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauNodalPolynomial

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabInterpolationCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSlabPolynomialFunctionRestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauScalarInterpolationBridgeInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauAffineIntegralInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildStepIndex
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The exact interpolation defect of a fixed vector polynomial at the selected
physical Radau nodes and its scaling under equal time subdivision. -/

public section

open MeasureTheory Polynomial Set

namespace SpaceTimeOptimality.Optimality

theorem heatRadauNodalPolynomialInternal_monic {k : ℕ} (r : Fin k → ℝ) :
    (heatRadauNodalPolynomialInternal r).Monic := monic_prod_X_sub_C r _

theorem heatRadauNodalPolynomialInternal_natDegree {k : ℕ} (r : Fin k → ℝ) :
    (heatRadauNodalPolynomialInternal r).natDegree = k := by
  simp only [heatRadauNodalPolynomialInternal, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_fin]

private theorem nodal_eval {k : ℕ} (r : Fin k → ℝ) (t : ℝ) :
    (heatRadauNodalPolynomialInternal r).eval t = ∏ i, (t-r i) := by
  simp only [heatRadauNodalPolynomialInternal, eval_prod, eval_sub, eval_X, eval_C]

variable {tEnd : {t : ℝ // 0 < t}}

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous restriction of the original polynomial to an actual slab. -/
@[expose] noncomputable def TimePartition.radauDefectInputInternal (P : TimePartition tEnd) (s : Fin P.slabCount)
    (p : PolynomialModule ℝ E) : ContinuousMap (P.slab s) E :=
  ⟨fun t => PolynomialModule.eval t.val p,
    (heatTemporalPolynomial_eval_continuous_internal p).comp continuous_subtype_val⟩

/-- For degree at most `k = j+2`, the actual selected Radau interpolation defect
is the monic physical node product times the coefficient of degree k. -/
theorem TimePartition.radauDefect_pointwise_internal (P : TimePartition tEnd) (s : Fin P.slabCount)
    (j : ℕ) (p : PolynomialModule ℝ E) (hp : ∀ n, j+2 < n → p.coeff n = 0) (t : P.slab s) :
    PolynomialModule.eval t.val p - (P.rightRadauInterpolation s j E (P.radauDefectInputInternal s p)).val t =
      (heatRadauNodalPolynomialInternal (P.rightRadauNode s j)).eval t.val • p.coeff (j+2) := by
  let r := P.rightRadauNode s j
  let W := heatRadauNodalPolynomialInternal r
  let D := W • PolynomialModule.single ℝ 0 (p.coeff (j+2))
  have hdeg : W.natDegree = j+2 := heatRadauNodalPolynomialInternal_natDegree r
  have htop : W.coeff (j+2) = 1 := hdeg ▸ (heatRadauNodalPolynomialInternal_monic r).coeff_natDegree
  have hbound : ∀ n, j+1 < n → (p-D).coeff n = 0 := by
    intro n hn
    change p.coeff n - (W • PolynomialModule.single ℝ 0 (p.coeff (j+2))).coeff n = 0
    simp only [PolynomialModule.smul_single_apply, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    by_cases hn' : n = j+2
    · subst n
      rw [htop, one_smul, sub_self]
    · have hgt : j+2 < n := by omega
      rw [hp n hgt, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt), zero_smul, sub_self]
  let q := P.rightRadauSlabRestrict s j E ⟨p-D,hbound⟩
  have hq : q = P.rightRadauInterpolation s j E (P.radauDefectInputInternal s p) := by
    apply (P.rightRadauInterpolation_iff s j E _ q).mpr
    intro i
    change PolynomialModule.eval (r i) (p-D) = PolynomialModule.eval (r i) p
    have hzero : W.eval (r i) = 0 := by
      rw [show W = heatRadauNodalPolynomialInternal r from rfl, nodal_eval]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [map_sub, D, PolynomialModule.eval_smul, hzero, zero_smul, sub_zero]
  rw [← hq]
  change PolynomialModule.eval t.val p - PolynomialModule.eval t.val (p-D) = _
  simp only [map_sub, sub_sub_cancel, D, PolynomialModule.eval_smul,
    PolynomialModule.eval_single, pow_zero, one_smul]
  abel

/-- The physical Bochner L² class of the nodal-product defect. -/
noncomputable def TimePartition.radauPolynomialDefectLpInternal (P : TimePartition tEnd) (s : Fin P.slabCount)
    (j : ℕ) (p : PolynomialModule ℝ E) : Lp E 2 (volume.restrict (P.slab s)) :=
  heatPolynomialModule_evalLp_Ioc_internal (P.cut s.castSucc) (P.cut s.succ)
    (P.cut_strictMono s.castSucc_lt_succ) (heatRadauNodalPolynomialInternal (P.rightRadauNode s j) •
      PolynomialModule.single ℝ 0 (p.coeff (j+2)))

private theorem defectLp_ae_product (P : TimePartition tEnd) (s : Fin P.slabCount)
    (j : ℕ) (p : PolynomialModule ℝ E) :
    ⇑(P.radauPolynomialDefectLpInternal s j p) =ᵐ[volume.restrict (P.slab s)]
      fun t => (heatRadauNodalPolynomialInternal (P.rightRadauNode s j)).eval t • p.coeff (j+2) := by
  let D := heatRadauNodalPolynomialInternal (P.rightRadauNode s j) • PolynomialModule.single ℝ 0 (p.coeff (j+2))
  have he := (heatPolynomialModule_eval_memLp_Ioc_internal D _ _ (P.cut_strictMono s.castSucc_lt_succ)).coeFn_toLp
  simpa only [TimePartition.radauPolynomialDefectLpInternal, heatPolynomialModule_evalLp_Ioc_internal,
    TimePartition.slab, D, PolynomialModule.eval_smul, PolynomialModule.eval_single, pow_zero, one_smul] using he

theorem TimePartition.radauPolynomialDefectLpInternal_ae (P : TimePartition tEnd) (s : Fin P.slabCount)
    (j : ℕ) (p : PolynomialModule ℝ E) (hp : ∀ n, j+2 < n → p.coeff n = 0) :
    ∀ᵐ t ∂volume.restrict (P.slab s), ∀ ht : t ∈ P.slab s,
      P.radauPolynomialDefectLpInternal s j p t = PolynomialModule.eval t p -
        (P.rightRadauInterpolation s j E (P.radauDefectInputInternal s p)).val ⟨t,ht⟩ := by
  filter_upwards [defectLp_ae_product P s j p] with t ht
  intro hmem
  exact ht.trans (P.radauDefect_pointwise_internal s j p hp ⟨t,hmem⟩).symm

end Normed

/-- Squared reference norm of the monic product at the selected unit Radau nodes. -/
noncomputable def heatRadauDefectUnitEnergyInternal (j : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ((heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)).eval x)^2

theorem heatRadauDefectUnitEnergyInternal_pos (j : ℕ) : 0 < heatRadauDefectUnitEnergyInternal j := by
  let r := heatRightRadauScalarUnitNodes_internal j
  let W := heatRadauNodalPolynomialInternal r
  have hr (i : Fin (j+2)) : 0 < r i := by
    have h := (heatRightRadau_unit_rule_iff j (heatRightRadauUnitRule_internal j)).mp rfl
    induction i using Fin.lastCases with
    | last => simp [r, heatRightRadauScalarUnitNodes_internal]
    | cast i => simpa only [r, heatRightRadauScalarUnitNodes_internal, Fin.snoc_castSucc] using (h.2.1 i).1
  have hne : W.eval 0 ≠ 0 := by
    rw [show W = heatRadauNodalPolynomialInternal r from rfl, nodal_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (ne_of_lt (hr i)))
  change 0 < ∫ x in (0 : ℝ)..1, (W.eval x)^2
  apply intervalIntegral.integral_pos zero_lt_one
  · fun_prop
  · exact fun x _ => sq_nonneg _
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, sq_pos_of_ne_zero hne⟩

private theorem physical_product_affine (P : TimePartition tEnd) (s : Fin P.slabCount) (j : ℕ) (x : ℝ) :
    (heatRadauNodalPolynomialInternal (P.rightRadauNode s j)).eval (P.cut s.castSucc + P.slabLength s*x) =
      (P.slabLength s)^(j+2) * (heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)).eval x := by
  rw [nodal_eval, nodal_eval]
  calc
    _ = ∏ i : Fin (j+2), (P.slabLength s * (x - heatRightRadauScalarUnitNodes_internal j i)) := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [TimePartition.rightRadauNode, TimePartition.slabLength, heatRightRadauScalarUnitNodes_internal]
      ring
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- The energy of the actual fixed polynomial's interpolation defect is the unit
energy times the physical length to `2k+1` times the squared top coefficient. -/
theorem TimePartition.radauPolynomialDefectLpInternal_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : TimePartition tEnd) (s : Fin P.slabCount) (j : ℕ) (p : PolynomialModule ℝ E) :
    ‖P.radauPolynomialDefectLpInternal s j p‖^2 =
      heatRadauDefectUnitEnergyInternal j * (P.slabLength s)^(2*(j+2)+1) * ‖p.coeff (j+2)‖^2 := by
  let D := P.radauPolynomialDefectLpInternal s j p
  let W := heatRadauNodalPolynomialInternal (P.rightRadauNode s j)
  let a := P.cut s.castSucc
  let b := P.cut s.succ
  let u := heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)
  have hab : a < b := P.cut_strictMono s.castSucc_lt_succ
  have he : ‖D‖^2 = ∫ t in a..b, (W.eval t)^2 * ‖p.coeff (j+2)‖^2 := by
    rw [← real_inner_self_eq_norm_sq D, L2.inner_def, intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [defectLp_ae_product P s j p] with t ht
    change inner ℝ (D t) (D t) = _
    change D t = W.eval t • p.coeff (j+2) at ht
    rw [real_inner_self_eq_norm_sq, ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hscale : (∫ t in a..b, (W.eval t)^2) = (P.slabLength s)^(2*(j+2)+1) * heatRadauDefectUnitEnergyInternal j := by
    have htransfer := heatRightRadau_affine_integral_internal a b hab (W^2)
    simp only [Polynomial.eval_pow] at htransfer
    rw [htransfer]
    change P.slabLength s * (∫ x in (0 : ℝ)..1, (W.eval (P.cut s.castSucc + P.slabLength s*x))^2) = _
    simp_rw [show ∀ x, W.eval (P.cut s.castSucc + P.slabLength s*x) = (P.slabLength s)^(j+2) * u.eval x from physical_product_affine P s j, mul_pow]
    rw [intervalIntegral.integral_const_mul]
    change _ = (P.slabLength s)^(2*(j+2)+1) * (∫ x in (0 : ℝ)..1, (u.eval x)^2)
    rw [← pow_mul, Nat.mul_comm (j+2) 2, pow_succ]
    ring
  change ‖D‖^2 = _
  rw [he, intervalIntegral.integral_mul_const, hscale]
  ring

/-- The classical k-th derivative of a degree-at-most-k vector polynomial is the
constant k! times its top coefficient. -/
theorem heatPolynomialModule_iteratedDeriv_top_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (p : PolynomialModule ℝ E)
    (hp : ∀ n, k < n → p.coeff n = 0) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => PolynomialModule.eval t p) x = (k.factorial : ℝ) • p.coeff k := by
  classical
  let f := fun (i : ℕ) (t : ℝ) => t^i • p.coeff i
  have hsum : (fun t : ℝ => PolynomialModule.eval t p) = fun t => ∑ i ∈ p.coeff.support, f i t := rfl
  have hd (i : ℕ) : iteratedDeriv k (f i) x = ((i.descFactorial k : ℝ) * x^(i-k)) • p.coeff i := by
    rw [show f i = fun t : ℝ => t^i • p.coeff i from rfl, iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_pow]
  rw [hsum, iteratedDeriv_fun_sum (fun i hi => (show ContDiffAt ℝ k (f i) x by dsimp [f]; fun_prop))]
  simp_rw [hd]
  rw [Finset.sum_eq_single k]
  · rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  · intro i hi hik
    have hlt : i < k := lt_of_le_of_ne (le_of_not_gt (fun hk => (Finsupp.mem_support_iff.mp hi) (hp i hk))) hik
    rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul, zero_smul]
  · intro hk
    rw [Finsupp.notMem_support_iff.mp hk, smul_zero]

/-- The source normalization with the actual k-th iterated derivative. The
positive reference number before the physical power depends only on the degree. -/
theorem TimePartition.radauPolynomialDefectLpInternal_norm_sq_iteratedDeriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : TimePartition tEnd)
    (s : Fin P.slabCount) (j : ℕ) (p : PolynomialModule ℝ E) (hp : ∀ n, j+2 < n → p.coeff n = 0) (x : ℝ) :
    ‖P.radauPolynomialDefectLpInternal s j p‖^2 =
      (heatRadauDefectUnitEnergyInternal j / ((j+2).factorial : ℝ)^2) * (P.slabLength s)^(2*(j+2)+1) *
        ‖iteratedDeriv (j+2) (fun t : ℝ => PolynomialModule.eval t p) x‖^2 := by
  rw [P.radauPolynomialDefectLpInternal_norm_sq, heatPolynomialModule_iteratedDeriv_top_internal _ p hp,
    norm_smul, Real.norm_natCast, mul_pow]
  have h : ((j+2).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- The fixed degree-k polynomial has an exact squared-defect reduction by
`m^(2k)` across the distinct fine slabs of one actual model equal section. -/
theorem TimePartition.actualEqualMSection_radauDefect_sum_eq_internal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : TimePartition tEnd) (k : {v : ℕ // 2 ≤ v}) (h : P.IsEqualMSectionStep Q k) :
    ∃ (i : Fin P.slabCount) (q : Fin (temporalSubdivisionCount k) ↪ Fin Q.slabCount),
      (∀ s, Q.cut (q s).castSucc = P.equalChildCut i k s.castSucc ∧
        Q.cut (q s).succ = P.equalChildCut i k s.succ) ∧
      ∀ p : {p : PolynomialModule ℝ E // ∀ n, k.val < n → p.coeff n = 0},
        (∑ s, ‖Q.radauPolynomialDefectLpInternal (q s) (k.val-2) p.val‖^2) =
          ‖P.radauPolynomialDefectLpInternal i (k.val-2) p.val‖^2 /
            (temporalSubdivisionCount k : ℝ)^(2*k.val) := by
  classical
  obtain ⟨i,hi⟩ := P.exists_actualEqualChildSlab Q k h
  choose q hleft hright _ hlen using hi
  have hq : Function.Injective q := by
    intro s t hst
    apply Fin.castSucc_injective (temporalSubdivisionCount k)
    apply (P.equalChildCut_strictMono i k).injective
    rw [← hleft s, ← hleft t, hst]
  refine ⟨i,⟨q,hq⟩, fun s => ⟨hleft s,hright s⟩, ?_⟩
  intro p
  have hk : k.val-2+2 = k.val := Nat.sub_add_cancel k.property
  have hm : (temporalSubdivisionCount k : ℝ) ≠ 0 := by exact_mod_cast (temporalSubdivisionCount_pos k).ne'
  change (∑ s, ‖Q.radauPolynomialDefectLpInternal (q s) (k.val-2) p.val‖^2) = _
  simp_rw [TimePartition.radauPolynomialDefectLpInternal_norm_sq, hlen, hk]
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, pow_succ (temporalSubdivisionCount k : ℝ)]
  field_simp

/-- The actual monic product over the selected nodes. -/
theorem heatRadauNodalPolynomialInternal_eq_prod {k : ℕ} (r : Fin k → ℝ) :
    heatRadauNodalPolynomialInternal r = ∏ i, (X-C (r i)) := by
  unfold heatRadauNodalPolynomialInternal
  exact Eq.symm rfl

/-- The reference energy is the physical integral of the squared nodal product. -/
theorem heatRadauDefectUnitEnergyInternal_eq_integral (j : ℕ) :
    heatRadauDefectUnitEnergyInternal j = ∫ t in (0:ℝ)..1,
      ((heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)).eval t)^2 := by
  unfold heatRadauDefectUnitEnergyInternal
  exact Eq.symm rfl

end SpaceTimeOptimality.Optimality
