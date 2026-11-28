module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedEnergyLowerBound

/-! The discrete energy controlled by the augmented supremum in the Radau companion paper:643–649. -/

public section
open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- A pair of represented functionals can be tested simultaneously on its own
normalized representing pair, even if the two test norms are defined by maps
into larger Hilbert spaces. -/
private theorem normPair_le_sup
    {A B H G : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (F : A →ₗ[ℝ] H) (L : B →ₗ[ℝ] G) (x : A) (y : B) :
    let scores := insert (0 : ℝ) {q | ∃ s v, ‖F s‖^2+‖L v‖^2≤1 ∧
      q=|inner ℝ (F x) (F s) + inner ℝ (L y) (L v)|}
    Real.sqrt (‖F x‖^2+‖L y‖^2) ≤ sSup scores := by
  intro scores
  have bounded : BddAbove scores := by
    refine ⟨‖F x‖+‖L y‖,?_⟩
    intro q hq
    rcases hq with rfl | ⟨s,v,unit,rfl⟩
    · positivity
    · have hF : ‖F s‖ ≤ 1 := by nlinarith only [unit,sq_nonneg ‖L v‖,sq_nonneg (‖F s‖-1)]
      have hL : ‖L v‖ ≤ 1 := by nlinarith only [unit,sq_nonneg ‖F s‖,sq_nonneg (‖L v‖-1)]
      apply (abs_add_le ..).trans
      exact add_le_add ((abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) hF))
        ((abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) hL))
  let N := Real.sqrt (‖F x‖^2+‖L y‖^2)
  have square : N^2 = ‖F x‖^2+‖L y‖^2 := Real.sq_sqrt (by positivity)
  apply le_csSup bounded
  change N ∈ scores
  by_cases hN : N = 0
  · rw [hN]
    exact Set.mem_insert _ _
  · have pos : 0 < N := (Real.sqrt_nonneg _).lt_of_ne (Ne.symm hN)
    refine Or.inr ⟨N⁻¹ • x,N⁻¹ • y,?_,?_⟩
    · simp only [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr pos.le),mul_pow]
      rw [← mul_add,← square,← mul_pow, inv_mul_cancel₀ hN,one_pow]
    · simp only [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq]
      rw [← mul_add,← square, sq,← mul_assoc,inv_mul_cancel₀ hN,one_mul,abs_of_pos pos]

/-- The augmented test supremum controls the discrete elliptic representative,
the ordinary Radau interpolant, and the incoming pivot norm together. -/
theorem PlaneNVBSpaceTimeMeshV2.radau_energy_le_augmented_testSup
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (p : {q : ℕ // 1 ≤ q})
    (k : {q : ℕ // 2 ≤ q}) (P : Q.trialStageInternal p k) :
    let D := Q.radauOrdinaryTestSpaceInternal p k
    let i : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let u₀ := (PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i)).value.val
    let du := (Q.trialStageAmbientInternal p k P).2.val.2.val.2
    ∃ z u : D,
      (∀ v : D, inner ℝ z.val v.val = heatTimeDualPairingInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω T du v.val) ∧
      (∀ s, ⇑u.val =ᵐ[volume.restrict (Q.time.slab s)] fun t =>
        PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal s (k.val-2) (P.val s)).val) ∧
      Real.sqrt (‖z.val‖^2 + ‖u.val‖^2 + ‖u₀‖^2) ≤
        2 * planeNVBAugmentedRadauTestSupInternal Q p k P := by
  intro D i u₀ du
  obtain ⟨z,u,hz,hu,form,energy,_⟩ := Q.exists_radau_energy_test p k P
  refine ⟨z,u,hz,hu,?_⟩
  let S := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let x : S := ⟨PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i),
    P.property.2.1 i _ ⟨le_rfl,(Q.time.cut_strictMono i.castSucc_lt_succ).le⟩⟩
  let F := (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).toLinearMap.comp S.subtype
  have pair (v : D) : planeNVBOrdinaryRadauResidualInternal Q p k P
      (Q.radauOrdinaryFamilyEquivInternal p k v) = inner ℝ (z+u).val v.val := by
    rw [form]
    exact (inner_add_left ..).symm
  have sup : Real.sqrt (‖u₀‖^2+‖(z+u).val‖^2) ≤ planeNVBAugmentedRadauTestSupInternal Q p k P := by
    unfold planeNVBAugmentedRadauTestSupInternal
    dsimp only
    rw [Q.trialStageAmbient_initialTrace_internal p k P]
    simp only [pair]
    exact normPair_le_sup F D.subtype x (z+u)
  rw [pair,real_inner_self_eq_norm_sq,real_inner_smul_right,real_inner_self_eq_norm_sq] at energy
  have e : ‖z.val‖^2 + ‖u.val‖^2 + ‖u₀‖^2 ≤ 2^2*(‖u₀‖^2+‖(z+u).val‖^2) := by
    change _ ≤ 2 * ‖u₀‖^2 + ‖(z+u).val‖^2 at energy
    nlinarith only [energy,sq_nonneg ‖u₀‖,sq_nonneg ‖(z+u).val‖]
  apply (Real.sqrt_le_sqrt e).trans
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2^2),Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left sup zero_le_two

end SpaceTimeOptimality.Optimality
