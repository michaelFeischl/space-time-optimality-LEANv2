module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauActualNodesLowExactInternal

/-!
# Uniqueness of interpolatory scalar quadrature weights

The degree-below-node-count rule determines every weight by testing the
corresponding Lagrange basis polynomial. Thus later source-scoped quadrature
properties can be stated for the actual unique weights.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_lagrange_weight_eq_integral_internal
    {k : ℕ} (r ω : Fin k → ℝ) (hinj : Function.Injective r)
    (hexact : ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin k, ω i * q.eval (r i))
    (i : Fin k) :
    ω i = ∫ t : ℝ, (Lagrange.basis Finset.univ r i).eval t
      ∂(volume.restrict (Ioo 0 1)) := by
  classical
  have hInjOn : Set.InjOn r (Finset.univ : Finset (Fin k)) := hinj.injOn
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hdegree : (Lagrange.basis Finset.univ r i).degree < (k : WithBot ℕ) := by
    rw [Lagrange.degree_basis hInjOn (Finset.mem_univ i)]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (show (↑(k - 1) : WithBot ℕ) < ↑k from
        WithBot.coe_lt_coe.mpr (Nat.sub_lt hk (by decide : 0 < 1)))
  have h := hexact (Lagrange.basis Finset.univ r i) hdegree
  have hsum : (∑ m : Fin k,
      ω m * (Lagrange.basis Finset.univ r i).eval (r m)) = ω i := by
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hInjOn (Finset.mem_univ i)]
      ring
    · intro m _ hmi
      rw [Lagrange.eval_basis_of_ne hmi.symm (Finset.mem_univ m)]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hsum] at h
  exact h.symm

theorem heatRightRadau_lagrange_weights_unique_internal
    {k : ℕ} (r : Fin k → ℝ) (hinj : Function.Injective r) :
    ∃! ω : Fin k → ℝ,
      ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
        (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
          ∑ i : Fin k, ω i * q.eval (r i) := by
  obtain ⟨ω, hω⟩ := heatRightRadau_lagrange_weights_exact_internal r hinj
  refine ⟨ω, hω, ?_⟩
  intro ω' hω'
  funext i
  calc
    ω' i = ∫ t : ℝ, (Lagrange.basis Finset.univ r i).eval t
      ∂(volume.restrict (Ioo 0 1)) :=
      heatRightRadau_lagrange_weight_eq_integral_internal r ω' hinj hω' i
    _ = ω i :=
      (heatRightRadau_lagrange_weight_eq_integral_internal r ω hinj hω i).symm

end SpaceTimeOptimality.Optimality
