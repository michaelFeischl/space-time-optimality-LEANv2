module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchHistoryInternal
import Lean.Elab.Tactic.Omega

/-!
# Current guards and legal resumes from actual initialized histories

Raw stage payloads carry no incoming guards. This module derives those guards
and memory-cost bounds from the actual event history, including resumptions.
-/

public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
variable {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}

/-- Budgets are monotone along every actual finite event history. -/
theorem budget_le_of_history {before after : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun s t : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target s action t) before after) :
    before.budget.val ≤ after.budget.val := by
  induction history with
  | refl => exact le_rfl
  | tail _ edge ih =>
      obtain ⟨action, event⟩ := edge
      exact ih.trans (budget_le_of_event event)

private theorem initialized_guards_of_history
    (initialBudget : {b : ℕ // 0 < b}) {last : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last) :
    match last.stage with
    | .ready => True
    | .skipped => last.budget.val < floor.val.cells.toFinset.card
    | .running s | .marked s _ | .retained s => s.cost ≤ last.budget.val
    | .capped s _ => s.cost ≤ last.budget.val ∧ last.budget.val < s.cost + 1 := by
  induction history with
  | refl => trivial
  | @tail before after history edge ih =>
      obtain ⟨action, event⟩ := edge
      have monotone := budget_le_of_event event
      cases event with
      | «initialize» B fits => exact fits
      | skip B tooLarge => exact tooLarge
      | select B s mark positive active maximal => exact ih
      | cap B s mark tooLarge => exact ⟨ih, tooLarge⟩
      | execute B s u mark terminal fits descent matched split penalties cost =>
          change u.cost ≤ B.val
          rw [cost]
          exact fits
      | retain B s stopped => exact ih
      | resumeSkipped B B' doubled => trivial
      | resumeCapped B B' s mark doubled fits => exact ih.1.trans monotone
      | resumeRetained B B' s doubled fits => exact ih.trans monotone

/-- A skipped initialized endpoint satisfies its current incoming skip guard. -/
theorem skip_guard_of_initialized_history
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (skipped : last.stage = .skipped) :
    last.budget.val < floor.val.cells.toFinset.card := by
  have guard := initialized_guards_of_history initialBudget history
  rw [skipped] at guard
  exact guard

/-- A capped initialized endpoint satisfies the cap guard at its current budget. -/
theorem cap_guard_of_initialized_history
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (capped : last.stage = .capped s mark) :
    last.budget.val < s.cost + 1 := by
  have guard := initialized_guards_of_history initialBudget history
  rw [capped] at guard
  exact guard.2

/-- Every actual initialized memory-bearing endpoint fits its current budget. -/
theorem cost_le_budget_of_initialized_history
    (initialBudget : {b : ℕ // 0 < b}) (last : PlaneNVBCappedSearchState a)
    (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (memory : last.stage = .running s ∨
      (∃ mark : s.LiveLeaf, last.stage = .marked s mark) ∨
      (∃ mark : s.LiveLeaf, last.stage = .capped s mark) ∨
      last.stage = .retained s) :
    s.cost ≤ last.budget.val := by
  have guard := initialized_guards_of_history initialBudget history
  rcases memory with running | ⟨mark, marked⟩ | ⟨mark, capped⟩ | retained
  · rw [running] at guard
    exact guard
  · rw [marked] at guard
    exact guard
  · rw [capped] at guard
    exact guard.1
  · rw [retained] at guard
    exact guard

/-- An initialized capped endpoint has spent exactly its current budget. -/
theorem cost_eq_budget_of_initialized_capped_history
    (initialBudget B : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B, .capped s mark⟩) :
    s.cost = B.val := by
  have bound := cost_le_budget_of_initialized_history initialBudget
    ⟨B, .capped s mark⟩ s history (Or.inr (Or.inr (Or.inl ⟨mark, rfl⟩)))
  have guard := cap_guard_of_initialized_history initialBudget
    ⟨B, .capped s mark⟩ s mark history rfl
  change s.cost ≤ B.val at bound
  change B.val < s.cost + 1 at guard
  omega

/-- A genuine skipped prefix resumes to ready at the requested doubled budget. -/
theorem resume_skipped_of_initialized_history
    (initialBudget B B' : {b : ℕ // 0 < b})
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B, .skipped⟩)
    (doubled : B'.val = 2 * B.val) :
    PlaneNVBCappedSearchEvent floor w target ⟨B, .skipped⟩ .resume ⟨B', .ready⟩ ∧
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B', .ready⟩ := by
  have event : PlaneNVBCappedSearchEvent floor w target
      ⟨B, .skipped⟩ .resume ⟨B', .ready⟩ := .resumeSkipped B B' doubled
  exact ⟨event, history.tail ⟨.resume, event⟩⟩

/-- A capped prefix resumes the identical pending mark and memory, deriving
its doubled-budget fit from the initialized history. -/
theorem resume_capped_of_initialized_history
    (initialBudget B B' : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B, .capped s mark⟩)
    (doubled : B'.val = 2 * B.val) :
    PlaneNVBCappedSearchEvent floor w target
      ⟨B, .capped s mark⟩ .resume ⟨B', .marked s mark⟩ ∧
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B', .marked s mark⟩ := by
  have bound := cost_le_budget_of_initialized_history initialBudget
    ⟨B, .capped s mark⟩ s history (Or.inr (Or.inr (Or.inl ⟨mark, rfl⟩)))
  have fits : s.cost ≤ B'.val := by
    change s.cost ≤ B.val at bound
    omega
  have event : PlaneNVBCappedSearchEvent floor w target
      ⟨B, .capped s mark⟩ .resume ⟨B', .marked s mark⟩ :=
    .resumeCapped B B' s mark doubled fits
  exact ⟨event, history.tail ⟨.resume, event⟩⟩

/-- A retained prefix resumes as running on the same memory. Its old stopping
status is not asserted at the new price. -/
theorem resume_retained_of_initialized_history
    (initialBudget B B' : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B, .retained s⟩)
    (doubled : B'.val = 2 * B.val) :
    PlaneNVBCappedSearchEvent floor w target
      ⟨B, .retained s⟩ .resume ⟨B', .running s⟩ ∧
    Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ ⟨B', .running s⟩ := by
  have bound := cost_le_budget_of_initialized_history initialBudget
    ⟨B, .retained s⟩ s history (Or.inr (Or.inr (Or.inr rfl)))
  have fits : s.cost ≤ B'.val := by
    change s.cost ≤ B.val at bound
    omega
  have event : PlaneNVBCappedSearchEvent floor w target
      ⟨B, .retained s⟩ .resume ⟨B', .running s⟩ :=
    .resumeRetained B B' s doubled fits
  exact ⟨event, history.tail ⟨.resume, event⟩⟩

end SpaceTimeOptimality.Optimality.PlaneNVBCappedSearchEvent
