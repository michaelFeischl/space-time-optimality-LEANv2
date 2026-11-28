module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauAffineLowExactInternal

/-!
# Ordered interior nodes followed by the right endpoint
-/

@[expose] public section

namespace SpaceTimeOptimality.Optimality

theorem heatRightRadau_snoc_strictMono_internal
    {n : ℕ} (ri : Fin n → ℝ) (b : ℝ)
    (hri : StrictMono ri) (hbelow : ∀ i, ri i < b) :
    StrictMono (Fin.snoc ri b) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
      exact (not_lt_of_ge j.le_last hij).elim
  | cast i =>
      induction j using Fin.lastCases with
      | last =>
          simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hbelow i
      | cast j =>
          simpa only [Fin.snoc_castSucc] using
            hri (Fin.castSucc_lt_castSucc_iff.mp hij)

end SpaceTimeOptimality.Optimality
