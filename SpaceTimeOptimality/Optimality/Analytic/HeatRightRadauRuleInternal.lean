module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Scalar right-Radau rules on a positive time slab

This is the data of a *proved* quadrature rule. Its existence for arbitrary `k` is
a separate theorem obligation; this structure does not assume such existence.
-/

@[expose] public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

/-- The exact scalar right-Radau data for `k ≥ 2` nodes on `(a,b]`.
The index `k-1` is the right endpoint node. -/
structure HeatRightRadauRuleInternal (k : ℕ) (hk : 2 ≤ k)
    (a b : ℝ) (hab : a < b) where
  node : Fin k → ℝ
  weight : Fin k → ℝ
  strictMono_node : StrictMono node
  first_gt_left : a < node ⟨0, by omega⟩
  last_eq_right : node ⟨k - 1, by omega⟩ = b
  weight_pos : ∀ i, 0 < weight i
  quadrature_exact : ∀ q : ℝ[X], q.natDegree ≤ 2 * k - 2 →
    (∫ t in a..b, q.eval t) = ∑ i : Fin k, weight i * q.eval (node i)
  last_weight : weight ⟨k - 1, by omega⟩ = (b - a) / (k : ℝ) ^ 2

end SpaceTimeOptimality.Optimality
