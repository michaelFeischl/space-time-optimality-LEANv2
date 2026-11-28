module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Sharp control of both ends of the projected polynomial. The left
endpoint estimate follows by reflecting the genuine vector polynomial. -/

public section

open MeasureTheory Set Polynomial
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem physicalNorm (a b : ℝ) (h : a<b) (P : PolynomialModule ℝ V) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b h P‖^2=∫ x in a..b, ‖PolynomialModule.eval x P‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le h.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal P a b h).coeFn_toLp] with x he
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : V => ‖z‖^2) he

/-- The sharp trace bound at the left physical time endpoint, with the
same (k+1)² factor as for the right endpoint. -/
theorem heatPolynomialModule_left_norm_sq_le_internal (a b : ℝ) (h : a<b)
    (k : ℕ) (P : PolynomialModule ℝ V) (hp : ∀ n,k<n → P.coeff n=0) :
    (b-a)*‖PolynomialModule.eval a P‖^2≤((k:ℝ)+1)^2*‖heatPolynomialModule_evalLp_Ioc_internal a b h P‖^2 := by
  let c := a+b
  let A : ℝ[X] := C c-X
  let R := ∑ i : Fin (k+1), A^i.val • PolynomialModule.single ℝ 0 (P.coeff i.val)
  have hR (n : ℕ) (hn : k<n) : R.coeff n=0 := by
    rw [show R.coeff n=∑ i : Fin (k+1), (A^i.val • PolynomialModule.single ℝ 0 (P.coeff i.val)).coeff n by
      simp only [R,PolynomialModule.coeff_sum,Finsupp.finsetSum_apply]]
    apply Finset.sum_eq_zero
    intro i _
    have hdeg : A.natDegree≤1 := by dsimp [A]; compute_degree
    have ht : (A^i.val).natDegree<n := by
      rw [natDegree_pow]
      exact (show i.val*A.natDegree≤k by
        have hle := Nat.mul_le_mul_left i.val hdeg
        simpa using hle.trans (by simpa using Nat.le_of_lt_succ i.isLt : i.val*1≤k)).trans_lt hn
    simp [coeff_eq_zero_of_natDegree_lt ht]
  let coeff := fun i : Fin (k+1) => P.coeff i
  have hP : heatTemporalPolynomial_ofCoeffs k coeff=P := by
    apply PolynomialModule.ext
    ext n
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hn : n<k+1
    · simp [hn,coeff]
    · rw [dif_neg hn,hp n (by omega)]
  have hval (t : ℝ) : PolynomialModule.eval t R=PolynomialModule.eval (c-t) P := by
    rw [← hP,heatTemporalPolynomial_ofCoeffs_eval]
    simp [R,A,PolynomialModule.eval_smul,PolynomialModule.eval_single,coeff]
  have hr := heatPolynomialModule_endpoint_norm_sq_le_internal a b h k R hR
  rw [physicalNorm,hval,show c-b=a by dsimp [c]; ring] at hr
  rw [physicalNorm]
  simp_rw [hval] at hr
  rw [intervalIntegral.integral_comp_sub_left (fun t => ‖PolynomialModule.eval t P‖^2) c,
    show c-b=a by dsimp [c]; ring,show c-a=b by dsimp [c]; ring] at hr
  exact hr

/-- Both sides of an arbitrary comparison mesh interface may use the
actual L² moment. This estimate is the left-sided part of its jump cost. -/
theorem heatTimeMomentOn_left_comparator_internal {a b : ℝ} {h : a<b} {k : ℕ}
    {u : Lp V 2 (volume.restrict (Ioc a b))} {P : PolynomialModule ℝ V}
    (hP : IsHeatTimeMomentOnInternal a b h k u P) (Q : PolynomialModule ℝ V) (hQ : ∀ n,k<n → Q.coeff n=0) :
    (b-a)*‖PolynomialModule.eval a P-PolynomialModule.eval a Q‖^2≤
      ((k:ℝ)+1)^2*‖u-heatPolynomialModule_evalLp_Ioc_internal a b h Q‖^2 := by
  have hD n (hn : k<n) : (P-Q).coeff n=0 := by change P.coeff n-Q.coeff n=0; rw [hP.1 n hn,hQ n hn,sub_self]
  have hb := heatPolynomialModule_left_norm_sq_le_internal a b h k (P-Q) hD
  rw [map_sub] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (heatTimeMomentOn_polynomialDifference_le_internal hP Q hQ) (sq_nonneg _))

end SpaceTimeOptimality.Optimality
