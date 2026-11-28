module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRuleCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSnocOrderInternal
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Positive selected right-Radau weights from upper-degree exactness. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

/-- A positive quadrature weight follows by testing exactness on the square
of its Lagrange basis polynomial. The endpoint node is permitted. -/
theorem heatRightRadau_weight_pos_of_high_exact_internal
    {k : ℕ} (r ω : Fin k → ℝ) (hk : 0 < k)
    (hinj : Function.Injective r) (hnode : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (hexact : ∀ q : ℝ[X], q.natDegree ≤ 2 * k - 2 →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin k, ω i * q.eval (r i))
    (i : Fin k) : 0 < ω i := by
  classical
  let B : ℝ[X] := Lagrange.basis Finset.univ r i
  have hInjOn : Set.InjOn r (Finset.univ : Finset (Fin k)) := hinj.injOn
  have hdegree : B.natDegree = k - 1 := by
    simpa only [B, Finset.card_univ, Fintype.card_fin] using
      Lagrange.natDegree_basis hInjOn (Finset.mem_univ i)
  have hdegreeSq : (B ^ 2).natDegree ≤ 2 * k - 2 := by
    calc
      (B ^ 2).natDegree ≤ 2 * B.natDegree := natDegree_pow_le
      _ = 2 * k - 2 := by rw [hdegree]; omega
  have hEval : B.eval (r i) = 1 :=
    Lagrange.eval_basis_self hInjOn (Finset.mem_univ i)
  have hPos : 0 < ∫ t in (0 : ℝ)..1, (B.eval t)^2 := by
    apply intervalIntegral.integral_pos (by norm_num)
    · fun_prop
    · intro x hx
      positivity
    · refine ⟨r i, hnode i, ?_⟩
      rw [hEval]
      norm_num
  have hPosSet : 0 < ∫ t : ℝ, (B.eval t)^2 ∂(volume.restrict (Ioo 0 1)) := by
    simpa only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] using hPos
  have hExact := hexact (B ^ 2) hdegreeSq
  have hSum : (∑ m : Fin k, ω m * (B ^ 2).eval (r m)) = ω i := by
    rw [Finset.sum_eq_single i]
    · rw [eval_pow, hEval]
      ring
    · intro m _ hmi
      rw [eval_pow, Lagrange.eval_basis_of_ne hmi.symm (Finset.mem_univ m)]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hSum] at hExact
  simp only [eval_pow] at hExact
  exact hPosSet.trans_eq hExact

/-- For the actual selected unit rule, the pending upper-degree exactness
alone implies every selected scalar weight is strictly positive. -/
theorem heatRightRadau_selected_weight_pos_internal (j : ℕ)
    (hExact :
      let U := heatRightRadauUnitRule_internal j
      let r : Fin (j + 2) → ℝ := Fin.snoc U.1 1
      ∀ q : ℝ[X], q.natDegree ≤ 2 * (j + 2) - 2 →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
          ∑ i : Fin (j + 2), U.2 i * q.eval (r i)) :
    ∀ i : Fin (j + 2), 0 < (heatRightRadauUnitRule_internal j).2 i := by
  let U := heatRightRadauUnitRule_internal j
  let r : Fin (j + 2) → ℝ := Fin.snoc U.1 1
  obtain ⟨hri, hroots, _⟩ := (heatRightRadau_unit_rule_iff j U).mp rfl
  have hrmono : StrictMono r :=
    heatRightRadau_snoc_strictMono_internal U.1 1 hri (fun i => (hroots i).2.1)
  have hnode : ∀ i, r i ∈ Icc (0 : ℝ) 1 := by
    intro i
    induction i using Fin.lastCases with
    | last => simp only [r, Fin.snoc_last]; constructor <;> norm_num
    | cast i =>
        simpa only [r, Fin.snoc_castSucc] using
          ⟨le_of_lt (hroots i).1, le_of_lt (hroots i).2.1⟩
  intro i
  exact heatRightRadau_weight_pos_of_high_exact_internal r U.2 (by omega)
    hrmono.injective hnode hExact i

end SpaceTimeOptimality.Optimality
