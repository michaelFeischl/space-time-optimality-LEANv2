module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimUniformFloorQualifiesExists
import Mathlib.Data.Nat.Find

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider

/-- The unique least qualifying offset, supplied to the target. -/
theorem wellDefined
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    {gStar : ℕ} {Cgrad : {c : ℝ // 1 ≤ c}}
    {CrCFL : {c : ℝ // 0 < c}} {s : {t : ℝ // 0 < t}} :
    ∃! q : ℕ, qualifies domain rootCount gStar Cgrad CrCFL s q ∧
      ∀ p < q, ¬ qualifies domain rootCount gStar Cgrad CrCFL s p := by
  classical
  let h := qualifies_exists domain rootCount gStar Cgrad CrCFL s
  refine ⟨Nat.find h, ⟨Nat.find_spec h, fun p hp => Nat.find_min h hp⟩, ?_⟩
  intro q hq
  have hle : Nat.find h ≤ q := Nat.find_min' h hq.1
  have hge : q ≤ Nat.find h := Nat.le_of_not_gt (fun hlt => hq.2 _ hlt (Nat.find_spec h))
  exact Nat.le_antisymm hge hle

end SpaceTimeOptimality.Optimality.OneDimUniformFloor.Provider
