module

public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! An actual directional derivative of a physical bivariate polynomial,
including evaluation on a triangle edge. -/

@[expose] public section

open MvPolynomial

namespace SpaceTimeOptimality.Optimality

local notation "P" => MvPolynomial (Fin 2) ℝ

/-- The scalar physical polynomial giving the directional derivative
along the fixed face normal. -/
noncomputable def planeNVBNormalPolynomialInternal (N : NVBPlane) (q : P) : P :=
  ∑ i : Fin 2,C (N i)*pderiv i q

theorem planeNVBNormalPolynomial_eval_internal (N x : NVBPlane) (q : P) :
    MvPolynomial.eval (fun i => x i) (planeNVBNormalPolynomialInternal N q)=
      ∑ i : Fin 2,N i*MvPolynomial.eval (fun j => x j) (pderiv i q) := by
  simp [planeNVBNormalPolynomialInternal]

private theorem direction_mul_X (N : NVBPlane) (q : P) (j : Fin 2) :
    planeNVBNormalPolynomialInternal N (q*X j)=planeNVBNormalPolynomialInternal N q*X j+q*C (N j) := by
  classical
  simp only [planeNVBNormalPolynomialInternal,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm
  · calc
      _ = ∑ i : Fin 2,if i=j then q*C (N j) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i=j
        · subst j
          simp [mul_comm]
        · simp [h,pderiv_X_of_ne (Ne.symm h)]
      _ = _ := by simp

/-- The polynomial formula coincides with the analytic derivative along
the line through x with velocity N, including at boundary points of a leaf. -/
theorem planeNVBNormalPolynomial_hasDerivAt_internal (N x : NVBPlane) (q : P) (s : ℝ) :
    HasDerivAt (fun t : ℝ => MvPolynomial.eval (fun i => x i+t*N i) q)
      (MvPolynomial.eval (fun i => x i+s*N i) (planeNVBNormalPolynomialInternal N q)) s := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [planeNVBNormalPolynomialInternal] using (hasDerivAt_const s a)
  | add q r hq hr =>
    have he : planeNVBNormalPolynomialInternal N (q+r)=planeNVBNormalPolynomialInternal N q+planeNVBNormalPolynomialInternal N r := by
      simp only [planeNVBNormalPolynomialInternal,map_add,mul_add,Finset.sum_add_distrib]
    simpa only [he,map_add,Pi.add_def] using HasDerivAt.add hq hr
  | mul_X q j hq =>
    have hj : HasDerivAt (fun t : ℝ => x j+t*N j) (N j) s := by
      simpa using ((hasDerivAt_id s).mul_const (N j)).const_add (x j)
    simpa only [direction_mul_X,map_add,map_mul,eval_X,eval_C,Pi.mul_def] using HasDerivAt.mul hq hj

/-- At a face point, normal differentiation uses only the owning
cell polynomial. The analytic line derivative is independent of any
extension of an almost-everywhere ambient Sobolev representative. -/
theorem planeNVBNormalPolynomial_deriv_internal (N x : NVBPlane) (q : P) :
    deriv (fun s : ℝ => MvPolynomial.eval (fun i => x i+s*N i) q) 0=
      MvPolynomial.eval (fun i => x i) (planeNVBNormalPolynomialInternal N q) := by
  simpa only [zero_mul,add_zero] using (planeNVBNormalPolynomial_hasDerivAt_internal N x q 0).deriv

theorem planeNVBNormalPolynomial_sub_internal (N : NVBPlane) (q r : P) :
    planeNVBNormalPolynomialInternal N (q-r)=planeNVBNormalPolynomialInternal N q-planeNVBNormalPolynomialInternal N r := by
  simp only [planeNVBNormalPolynomialInternal,map_sub,mul_sub,Finset.sum_sub_distrib]

theorem planeNVBNormalPolynomial_negNormal_internal (N : NVBPlane) (q : P) :
    planeNVBNormalPolynomialInternal (-N) q= -planeNVBNormalPolynomialInternal N q := by
  simp [planeNVBNormalPolynomialInternal,Finset.sum_neg_distrib]

end SpaceTimeOptimality.Optimality
