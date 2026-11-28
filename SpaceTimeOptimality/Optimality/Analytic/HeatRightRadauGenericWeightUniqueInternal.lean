module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic

/-!
# Uniqueness of a finite interpolatory rule for any scalar polynomial functional

Only exactness below the node count is used. This applies unchanged to
integrals on any actual positive time slab.
-/

@[expose] public section

open Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_generic_weights_unique_internal
    {k : ℕ} (r : Fin k → ℝ) (hinj : Function.Injective r)
    (F : ℝ[X] → ℝ) (ω ω' : Fin k → ℝ)
    (hω : ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
      F q = ∑ i : Fin k, ω i * q.eval (r i))
    (hω' : ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
      F q = ∑ i : Fin k, ω' i * q.eval (r i)) :
    ω = ω' := by
  classical
  funext i
  have hInjOn : Set.InjOn r (Finset.univ : Finset (Fin k)) := hinj.injOn
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hdegree : (Lagrange.basis Finset.univ r i).degree < (k : WithBot ℕ) := by
    rw [Lagrange.degree_basis hInjOn (Finset.mem_univ i)]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (show (↑(k - 1) : WithBot ℕ) < ↑k from
        WithBot.coe_lt_coe.mpr (Nat.sub_lt hk (by decide : 0 < 1)))
  have hsum (ν : Fin k → ℝ) :
      (∑ m : Fin k, ν m * (Lagrange.basis Finset.univ r i).eval (r m)) = ν i := by
    rw [Finset.sum_eq_single i]
    · rw [Lagrange.eval_basis_self hInjOn (Finset.mem_univ i)]
      ring
    · intro m _ hmi
      rw [Lagrange.eval_basis_of_ne hmi.symm (Finset.mem_univ m)]
      ring
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have h₁ := hω (Lagrange.basis Finset.univ r i) hdegree
  have h₂ := hω' (Lagrange.basis Finset.univ r i) hdegree
  rw [hsum] at h₁ h₂
  exact h₁.symm.trans h₂

end SpaceTimeOptimality.Optimality
