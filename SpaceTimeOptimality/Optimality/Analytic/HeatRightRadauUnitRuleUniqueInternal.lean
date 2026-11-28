module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauOrderedRootsUniqueInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauGenericWeightUniqueInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauSnocOrderInternal

/-!
# Uniqueness of the low-degree unit right-Radau rule

The interior nodes are fixed by the monic orthogonal polynomial and their
increasing order. The right endpoint is fixed at `1`; exactness below the
node count then fixes the weights by Lagrange interpolation.
-/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_unit_rule_unique_internal
    (j : ℕ) (ri ri' : Fin (j + 1) → ℝ)
    (ω ω' : Fin (j + 2) → ℝ)
    (hmono : StrictMono ri) (hmono' : StrictMono ri')
    (hroot : ∀ i, 0 < ri i ∧ ri i < 1 ∧
      (heatRightRadauOrthogonalPolynomial_internal j).eval (ri i) = 0)
    (hroot' : ∀ i, 0 < ri' i ∧ ri' i < 1 ∧
      (heatRightRadauOrthogonalPolynomial_internal j).eval (ri' i) = 0)
    (hexact : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin (j + 2), ω i * q.eval ((Fin.snoc ri 1 : Fin (j + 2) → ℝ) i))
    (hexact' : ∀ q : ℝ[X], q.degree < ((j + 2 : ℕ) : WithBot ℕ) →
      (∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1))) =
        ∑ i : Fin (j + 2), ω' i * q.eval ((Fin.snoc ri' 1 : Fin (j + 2) → ℝ) i)) :
    ri = ri' ∧
      (Fin.snoc ri 1 : Fin (j + 2) → ℝ) =
        (Fin.snoc ri' 1 : Fin (j + 2) → ℝ) ∧ ω = ω' := by
  have hri : ri = ri' :=
    heatRightRadauOrderedInteriorRoots_unique_internal
      j ri ri' hmono hmono' hroot hroot'
  subst ri'
  have hnode : StrictMono (Fin.snoc ri 1) :=
    heatRightRadau_snoc_strictMono_internal ri 1 hmono
      (fun i => (hroot i).2.1)
  have hω : ω = ω' :=
    heatRightRadau_generic_weights_unique_internal
      (Fin.snoc ri 1) hnode.injective
      (fun q : ℝ[X] => ∫ t : ℝ, q.eval t ∂(volume.restrict (Ioo 0 1)))
      ω ω' hexact hexact'
  exact ⟨rfl, rfl, hω⟩

end SpaceTimeOptimality.Optimality
