module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchEvent
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Lean.Elab.Tactic.Omega

/-!
History induction for the actual capped planar search. Pending activity is
derived from selection and preserved through cap/resume; it is not an
assumption on an arbitrary execute event.
-/

public section

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

namespace PlaneNVBCappedSearchState

/-- Every actual search state has a positive price at a positive fixed target. -/
theorem price_pos (s : PlaneNVBCappedSearchState a)
    (target : {t : NNReal // 0 < t}) : 0 < s.price target := by
  exact div_pos (pow_pos target.property 2) (Nat.cast_pos.mpr s.budget.property)

end PlaneNVBCappedSearchState

namespace PlaneNVBCappedSearchEvent

variable {floor : PlaneNVBMeshV2 Ω r a} {w : PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}}

/-- Only resumption changes the budget, and it doubles the positive budget. -/
theorem budget_le_of_event
    {before after : PlaneNVBCappedSearchState a}
    {action : PlaneNVBCappedSearchAction r}
    (event : PlaneNVBCappedSearchEvent floor w target before action after) :
    before.budget.val ≤ after.budget.val := by
  cases event <;> dsimp only <;> omega

/-- Every local event preserves or decreases the price. -/
theorem price_le_of_event
    {before after : PlaneNVBCappedSearchState a}
    {action : PlaneNVBCappedSearchAction r}
    (event : PlaneNVBCappedSearchEvent floor w target before action after) :
    after.price target ≤ before.price target := by
  apply div_le_div_of_nonneg_left zero_le (Nat.cast_pos.mpr before.budget.property)
  exact Nat.cast_le.mpr (budget_le_of_event event)

/-- Price monotonicity along every finite legal event history. -/
theorem price_le_of_history
    {before after : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun s t : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target s action t) before after) :
    after.price target ≤ before.price target := by
  induction history with
  | refl => exact le_rfl
  | tail _ edge ih =>
      obtain ⟨action, event⟩ := edge
      exact (price_le_of_event event).trans ih

private def stage_invariant (Q : PlaneNVBCappedSearchMemory a → Prop)
    (w : PlaneNVBNode r → NNReal) (β : NNReal) : PlaneNVBCappedSearchStage a → Prop
  | .ready | .skipped => True
  | .running s | .retained s => Q s
  | .marked s mark | .capped s mark =>
      Q s ∧ 0 < w mark.val ∧ β < s.priority w mark

private theorem stage_invariant_of_history
    (Q : PlaneNVBCappedSearchMemory a → Prop) (β : NNReal)
    (initial : Q ⟨floor, fun _ => 0, floor.val.cells.toFinset.card⟩)
    (execute : ∀ (B : {b : ℕ // 0 < b}) (s u : PlaneNVBCappedSearchMemory a)
      (mark terminal : s.LiveLeaf),
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked s mark⟩
        (.execute mark.val terminal.val) ⟨B, .running u⟩ →
      Q s → 0 < w mark.val → β < s.priority w mark → Q u)
    (initialBudget : {b : ℕ // 0 < b})
    {last : PlaneNVBCappedSearchState a}
    (history : Relation.ReflTransGen
      (fun s t : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target s action t)
      ⟨initialBudget, .ready⟩ last) :
    β ≤ last.price target → stage_invariant Q w β last.stage := by
  induction history with
  | refl => intro _; trivial
  | @tail before after history edge ih =>
      intro hβ
      obtain ⟨action, event⟩ := edge
      have previous := ih (hβ.trans (price_le_of_event event))
      cases event with
      | «initialize» B fits => exact initial
      | skip B tooLarge => trivial
      | select B s mark positive active maximal =>
          exact ⟨previous, positive, hβ.trans_lt active⟩
      | cap B s mark tooLarge => exact previous
      | execute B s u mark terminal fits descent matched split penalties cost =>
          exact execute B s u mark terminal
            (.execute B s u mark terminal fits descent matched split penalties cost)
            previous.1 previous.2.1 previous.2.2
      | retain B s stopped => exact previous
      | resumeSkipped B B' doubled => trivial
      | resumeCapped B B' s mark doubled fits => exact previous
      | resumeRetained B B' s doubled fits => exact previous

/-- Internal induction rule for a memory property: the actual initialized
history supplies positive weight and activity at any price below its final
price. A consumer must prove the initial and execute cases inside its proof. -/
theorem memory_invariant_of_history
    (Q : PlaneNVBCappedSearchMemory a → Prop) (β : NNReal)
    (initial : Q ⟨floor, fun _ => 0, floor.val.cells.toFinset.card⟩)
    (execute : ∀ (B : {b : ℕ // 0 < b}) (s u : PlaneNVBCappedSearchMemory a)
      (mark terminal : s.LiveLeaf),
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked s mark⟩
        (.execute mark.val terminal.val) ⟨B, .running u⟩ →
      Q s → 0 < w mark.val → β < s.priority w mark → Q u)
    (initialBudget : {b : ℕ // 0 < b})
    (last : PlaneNVBCappedSearchState a) (s : PlaneNVBCappedSearchMemory a)
    (history : Relation.ReflTransGen
      (fun before after : PlaneNVBCappedSearchState a =>
        ∃ action, PlaneNVBCappedSearchEvent floor w target before action after)
      ⟨initialBudget, .ready⟩ last)
    (memory : last.stage = .running s ∨
      (∃ mark : s.LiveLeaf, last.stage = .marked s mark) ∨
      (∃ mark : s.LiveLeaf, last.stage = .capped s mark) ∨
      last.stage = .retained s)
    (price : β ≤ last.price target) : Q s := by
  have invariant := stage_invariant_of_history Q β initial execute initialBudget history price
  rcases memory with running | ⟨mark, marked⟩ | ⟨mark, capped⟩ | retained
  · rw [running] at invariant
    exact invariant
  · rw [marked] at invariant
    exact invariant.1
  · rw [capped] at invariant
    exact invariant.1
  · rw [retained] at invariant
    exact invariant

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality
