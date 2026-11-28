module

public import SpaceTimeOptimality.PetrovGalerkin.VarianceBasic

/-! A maximizing barycenter in the Hilbert quasi-orthogonality theorem has
variance controlled by its distance to each positively weighted point.
Removing half the weight of that point suffices for a uniform bound. -/

public section

open SpaceTimeOptimality.PetrovGalerkin

namespace SpaceTimeOptimality.Optimality

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- An active point of a maximizing finite distribution controls the
variance with factor two. No lower bound on its positive weight is needed. -/
theorem maximalVariance_le_two_active_distance_internal (x : ℕ → U) (n : ℕ) (hn : 1≤n)
    (I : Finset ℕ) (hI : I.Nonempty) (hIn : I ⊆ Finset.Icc 1 n) (w : ℕ → ℝ)
    (hw : ∀ i ∈ I, 0≤w i ∧ w i≤1) (hs : ∑ i ∈ I, w i = 1)
    (hmax : (∑ i ∈ I, w i*‖x i-∑ j ∈ I, w j • x j‖^2) = maximalVariance U x n hn I hI hIn)
    (j : ℕ) (hj : j ∈ I) (hjw : 0 < w j) :
    maximalVariance U x n hn I hI hIn ≤ 2*‖x j-∑ i ∈ I, w i • x i‖^2 := by
  classical
  let a := w j/2
  let b := 1-a
  have ha : 0<a := half_pos hjw
  have hb : (1/2:ℝ) ≤ b := by dsimp [b,a]; linarith only [(hw j hj).2]
  have hbp : 0<b := by linarith
  let d := fun i : ℕ => if i=j then a else 0
  let v := fun i => (w i-d i)/b
  have hd : (∑ i ∈ I,d i) = a := by simp [d,hj]
  have hv (i) (hi : i∈I) : 0≤v i := by
    apply div_nonneg _ hbp.le
    by_cases h : i=j
    · subst i; simp only [d,ite_true]; dsimp [a]; linarith
    · simp only [d,ite_eq_right h,sub_zero]; exact (hw i hi).1
  have hvs : (∑ i ∈ I,v i)=1 := by
    simp only [v,← Finset.sum_div,Finset.sum_sub_distrib,hs,hd]
    exact div_self hbp.ne'
  have hv' (i) (hi : i∈I) : 0≤v i ∧ v i≤1 :=
    ⟨hv i hi,(Finset.single_le_sum hv hi).trans_eq hvs⟩
  let m := ∑ i ∈ I, w i • x i
  let m' := ∑ i ∈ I, v i • x i
  let V := maximalVariance U x n hn I hI hIn
  let V' := ∑ i ∈ I, v i * ‖x i-m'‖^2
  have hV' : V'≤V := objective_le_maximalVariance U x n hn I hI hIn v hv' hvs
  have hwv (i) : b*v i = w i-d i := by dsimp [v]; field_simp
  have hdm : (∑ i ∈ I,d i • x i) = a • x j := by
    simp only [d,ite_smul,zero_smul,Finset.sum_ite_eq',hj,ite_true]
  have hm : b • m' = m-a • x j := by
    simp only [m',Finset.smul_sum,smul_smul,hwv,sub_smul,Finset.sum_sub_distrib,hdm,m]
  have he : b • (m'-m) = a • (m-x j) := by
    rw [smul_sub,hm]
    dsimp only [b]
    rw [sub_smul,one_smul,smul_sub]
    abel
  let Z := ‖x j-m‖^2
  have hdist : b^2*‖m'-m‖^2 = a^2*Z := by
    have h := congrArg (fun z : U => ‖z‖^2) he
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hbp,abs_of_pos ha,mul_pow,norm_sub_rev m (x j),Z] using h
  have hsplit : b*(∑ i ∈ I, v i * ‖x i-m‖^2) = V-a*Z := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc,hwv,sub_mul]
    rw [Finset.sum_sub_distrib]
    rw [show V = (∑ i ∈ I, w i*‖x i-m‖^2) from hmax.symm]
    congr 1
    simp [d,ite_mul,hj,Z]
  have hpy : (∑ i ∈ I, v i*‖x i-m‖^2) = V'+‖m'-m‖^2 :=
    weighted_sq_distance_eq_variance_add I v x hvs m
  rw [hpy] at hsplit
  have hscaled := congrArg (b*·) hsplit
  have hupper := mul_le_mul_of_nonneg_left hV' (sq_nonneg b)
  have hmain : a*(b*V) ≤ a*Z := by
    have habV : a*b*V = b*V-b^2*V := by dsimp [b]; ring
    have haZ : a*Z = a^2*Z+b*(a*Z) := by dsimp [b]; ring
    nlinarith only [hupper,hscaled,hdist,habV,haZ]
  have hZb := le_of_mul_le_mul_left hmain ha
  by_cases hneg : V<0
  · exact hneg.le.trans (mul_nonneg (by norm_num) (sq_nonneg _))
  · have h := mul_le_mul_of_nonneg_right hb (le_of_not_gt hneg)
    linarith only [h,hZb]

end SpaceTimeOptimality.Optimality
