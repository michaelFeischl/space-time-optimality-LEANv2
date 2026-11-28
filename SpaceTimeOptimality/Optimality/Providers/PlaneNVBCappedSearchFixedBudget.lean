module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
import Lean.Elab.Tactic.Omega

/-!
Well-foundedness of local capped-search events at an unchanged positive budget.
The measure covers every raw memory, including costs above the budget.
-/

public section

namespace SpaceTimeOptimality.Optimality.Provider

private def fixedBudgetRank {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r} (s : PlaneNVBCappedSearchState a) : ℕ :=
  match s.stage with
  | .ready => 2 * s.budget.val + 3
  | .running memory => 2 * (s.budget.val - memory.cost) + 2
  | .marked memory _ => 2 * (s.budget.val - memory.cost) + 1
  | .skipped | .capped _ _ | .retained _ => 0

private theorem fixedBudgetRank_lt_of_event
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}
    {before after : PlaneNVBCappedSearchState a}
    {action : PlaneNVBCappedSearchAction r}
    (event : PlaneNVBCappedSearchEvent floor w target before action after)
    (sameBudget : before.budget = after.budget) :
    fixedBudgetRank after < fixedBudgetRank before := by
  cases event with
  | «initialize» B _ =>
      dsimp [fixedBudgetRank]
      omega
  | skip B _ =>
      dsimp [fixedBudgetRank]
      omega
  | select B s mark _ _ _ =>
      dsimp [fixedBudgetRank]
      omega
  | cap B s mark _ =>
      dsimp [fixedBudgetRank]
      omega
  | execute B s u mark terminal fits _ _ _ _ cost =>
      dsimp [fixedBudgetRank]
      omega
  | retain B s _ =>
      dsimp [fixedBudgetRank]
      omega
  | resumeSkipped B B' doubled =>
      have sameValue : B.val = B'.val := congrArg Subtype.val sameBudget
      have positive := B.property
      omega
  | resumeCapped B B' s mark doubled _ =>
      have sameValue : B.val = B'.val := congrArg Subtype.val sameBudget
      have positive := B.property
      omega
  | resumeRetained B B' s doubled _ =>
      have sameValue : B.val = B'.val := congrArg Subtype.val sameBudget
      have positive := B.property
      omega

/-- Every local event with unchanged positive budget decreases a natural measure. -/
theorem planeNVBCappedSearchFixedBudget
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}} :
    WellFounded (fun after before : PlaneNVBCappedSearchState a =>
      before.budget = after.budget ∧
        ∃ action : PlaneNVBCappedSearchAction r,
          PlaneNVBCappedSearchEvent floor w target before action after) := by
  apply Subrelation.wf (r := InvImage Nat.lt fixedBudgetRank)
  · intro after before edge
    obtain ⟨sameBudget, action, event⟩ := edge
    exact fixedBudgetRank_lt_of_event event sameBudget
  · exact (measure fixedBudgetRank).wf

end SpaceTimeOptimality.Optimality.Provider
