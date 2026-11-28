module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weight properties of a scalar right-Radau rule follow from exactness
through degree 2k−2 at distinct positive unit nodes ending at 1. -/

public section

open Polynomial Finset MeasureTheory

namespace SpaceTimeOptimality.Optimality

private theorem nodal_basis_derivative {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r)
    (i : Fin k) :
    (Lagrange.basis univ r i).derivative.eval (r i) =
      ∑ j ∈ univ.erase i, (r i - r j)⁻¹ := by
  rw [Lagrange.basis, derivative_prod_finset, eval_finsetSum]
  apply sum_congr rfl
  intro j hj
  rw [eval_mul, eval_prod]
  have hone : (∏ l ∈ (univ.erase i).erase j, (Lagrange.basisDivisor (r i) (r l)).eval (r i)) = 1 := by
    apply prod_eq_one
    intro l hl
    exact Lagrange.eval_basisDivisor_left_of_ne (hr.ne (ne_of_mem_erase (mem_of_mem_erase hl)).symm)
  rw [hone, one_mul]
  simp only [Lagrange.basisDivisor, derivative_C_mul, derivative_X_sub_C, mul_one, eval_C]

private theorem sum_nodal_basis_derivative {k : ℕ} (r : Fin k → ℝ) (hr : Function.Injective r) :
    2 * (∑ i, r i * (Lagrange.basis univ r i).derivative.eval (r i)) =
      (k : ℝ) * ((k : ℝ) - 1) := by
  classical
  let a (i j : Fin k) := r i * (r i - r j)⁻¹
  have hsum (i : Fin k) :
      r i * (Lagrange.basis univ r i).derivative.eval (r i) = ∑ j, a i j := by
    rw [nodal_basis_derivative r hr, mul_sum, ← add_sum_erase univ _ (mem_univ i)]
    simp [a]
  have hpair (i j : Fin k) : a i j + a j i = if i = j then 0 else 1 := by
    by_cases h : i = j
    · subst j; simp [a]
    · rw [if_neg h]
      dsimp [a]
      rw [← neg_sub (r i) (r j), inv_neg]
      field_simp [sub_ne_zero.mpr (hr.ne h)]
      ring
  simp_rw [hsum]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, hpair]
  by_cases hk : k = 0
  · subst k; simp
  have hrow (i : Fin k) : (∑ j : Fin k, if i = j then (0 : ℝ) else 1) = k - 1 := by
    rw [← add_sum_erase univ _ (mem_univ i)]
    rw [if_pos rfl, zero_add]
    rw [show (∑ j ∈ univ.erase i, if i = j then (0 : ℝ) else 1) =
      ∑ _j ∈ univ.erase i, (1 : ℝ) from sum_congr rfl (fun j hj => if_neg (ne_of_mem_erase hj).symm)]
    simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ k)]
  simp_rw [hrow]
  simp [nsmul_eq_mul]
  ring

private theorem integral_nodal_basis_derivative_test {k : ℕ} (hk : 2 ≤ k)
    (r w : Fin k → ℝ) (hr : Function.Injective r)
    (hexact : ∀ q : ℝ[X], q.natDegree ≤ 2*k-2 →
      (∫ t in (0 : ℝ)..1, q.eval t) = ∑ i, w i * q.eval (r i))
    (i : Fin k) (c : ℝ) :
    (1 - c) * ((Lagrange.basis univ r i).eval 1)^2 -
      (0 - c) * ((Lagrange.basis univ r i).eval 0)^2 =
        w i * (1 + 2 * (r i - c) * (Lagrange.basis univ r i).derivative.eval (r i)) := by
  let L := Lagrange.basis univ r i
  let q := (X - C c) * L ^ 2
  have hL : L.natDegree = k - 1 := by
    simpa [L] using Lagrange.natDegree_basis (s := (univ : Finset (Fin k))) hr.injOn (mem_univ i)
  have hdeg : q.derivative.natDegree ≤ 2*k-2 := by
    have hq : q.natDegree ≤ (X - C c).natDegree + (L^2).natDegree := natDegree_mul_le
    rw [natDegree_X_sub_C, natDegree_pow, hL] at hq
    have := natDegree_derivative_le q
    omega
  have h := (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => q.hasDerivAt t) ((continuous_iff_continuousAt.mpr fun t =>
      (q.derivative.hasDerivAt t).continuousAt).intervalIntegrable 0 1)).symm.trans
    (hexact q.derivative hdeg)
  have hder (x : ℝ) : q.derivative.eval x = (L.eval x)^2 + 2*(x-c)*L.eval x*L.derivative.eval x := by
    simp [q, derivative_mul, derivative_sq]
    ring
  rw [Finset.sum_eq_single i] at h
  · have hii : L.eval (r i) = 1 := Lagrange.eval_basis_self hr.injOn (mem_univ i)
    rw [hder, hii] at h
    simpa only [q, eval_mul, eval_sub, eval_X, eval_C, eval_pow, one_pow, mul_one] using h
  · intro j _ hji
    have hij : L.eval (r j) = 0 := Lagrange.eval_basis_of_ne hji.symm (mem_univ j)
    simp only [hder, hij, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero]
  · simp

/-- At a right endpoint the positive interpolatory weights of a rule
exact through degree 2k−2 give weight 1/k² on the unit interval. -/
theorem heatRadau_unit_endpoint_weight_of_exact {k : ℕ} (hk : 2 ≤ k)
    (r w : Fin k → ℝ) (hr : Function.Injective r) (e : Fin k) (he : r e = 1)
    (hw : ∀ i, 0 < w i)
    (hexact : ∀ q : ℝ[X], q.natDegree ≤ 2*k-2 →
      (∫ t in (0 : ℝ)..1, q.eval t) = ∑ i, w i * q.eval (r i)) :
    w e = 1 / (k : ℝ)^2 := by
  classical
  let d i := r i * (Lagrange.basis univ r i).derivative.eval (r i)
  have hrow (i : Fin k) : 1 + 2*d i = if i = e then (w e)⁻¹ else 0 := by
    have h := integral_nodal_basis_derivative_test hk r w hr hexact i 0
    by_cases hi : i = e
    · subst i
      have hval : (Lagrange.basis univ r e).eval 1 = 1 := he ▸ Lagrange.eval_basis_self hr.injOn (mem_univ e)
      rw [if_pos rfl]
      apply mul_left_cancel₀ (hw e).ne'
      rw [mul_inv_cancel₀ (hw e).ne']
      simpa [hval, d, mul_assoc] using h.symm
    · rw [if_neg hi]
      have hval : (Lagrange.basis univ r i).eval 1 = 0 := he ▸ Lagrange.eval_basis_of_ne hi (mem_univ e)
      have hz : w i * (1 + 2*d i) = 0 := by simpa [hval, d, mul_assoc] using h.symm
      exact (mul_eq_zero.mp hz).resolve_left (hw i).ne'
  have hsum := Finset.sum_congr (s₁ := univ) rfl (fun i _ => hrow i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true] at hsum
  have htrace := sum_nodal_basis_derivative r hr
  change 2 * (∑ i, d i) = _ at htrace
  have hinv : (w e)⁻¹ = (k : ℝ)^2 := by linarith [hsum, htrace]
  rw [← hinv, one_div, inv_inv]

end SpaceTimeOptimality.Optimality
