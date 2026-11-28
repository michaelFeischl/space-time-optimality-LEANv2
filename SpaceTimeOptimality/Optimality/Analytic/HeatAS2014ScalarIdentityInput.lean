module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauUnitRule
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact scalar unit right-Radau identity cited as AS2014 Lemma 3.1(23). -/

@[expose] public section

open Polynomial MeasureTheory intervalIntegral

namespace SpaceTimeOptimality.Optimality

/-- The scalar unit-interval identity of Andreev--Schweitzer Lemma 3.1(23),
for every polynomial satisfying the complete selected-node interpolation
characterization. This is an explicit cited-input proposition. -/
def as2014RightRadauScalarUnitIdentity : Prop :=
  ∀ (j : ℕ) (p R : ℝ[X]),
    p.natDegree ≤ j + 2 →
    R.degree < ((j + 2 : ℕ) : WithBot ℕ) →
    (∀ i : Fin (j + 2),
      R.eval ((Fin.snoc (heatRightRadauUnitRule_internal j).1 1 :
        Fin (j + 2) → ℝ) i) =
        p.eval ((Fin.snoc (heatRightRadauUnitRule_internal j).1 1 :
          Fin (j + 2) → ℝ) i)) →
    (∫ t in (0 : ℝ)..1, p.derivative.eval t * R.eval t) =
      (∫ t in (0 : ℝ)..1, p.derivative.eval t * p.eval t) +
        (1 / 2 : ℝ) * (p.eval 0 - R.eval 0) ^ 2

end SpaceTimeOptimality.Optimality
