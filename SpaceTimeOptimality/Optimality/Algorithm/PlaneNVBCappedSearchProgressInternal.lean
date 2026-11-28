module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchSuccessorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBEdgeStarV2DescentInternal
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sets
import Lean.Elab.Tactic.Omega

/-!
Actual local progress and terminal classification for raw capped planar search
states. Every maximizing tie remains legal; no initialized history, activity
certificate, or bound on the raw cost is assumed.
-/

public section

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchEvent

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Ready always initializes or skips, preserving the actual budget. -/
theorem exists_fixed_budget_successor_ready
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (B : {b : ℕ // 0 < b}) :
    ∃ (action : PlaneNVBCappedSearchAction r) (next : PlaneNVBCappedSearchState a),
      B = next.budget ∧ PlaneNVBCappedSearchEvent floor w target ⟨B, .ready⟩ action next := by
  classical
  by_cases fits : floor.val.cells.toFinset.card ≤ B.val
  · exact ⟨.initialize, _, rfl, .initialize B fits⟩
  · exact ⟨.skip, _, rfl, .skip B (lt_of_not_ge fits)⟩

/-- Every maximizing live leaf is a legal selection when stopping fails.
In particular, there is no fixed selector restricting maximizing ties. -/
theorem select_of_maximal_of_not_stopped
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (B : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf)
    (maximal : ∀ n : s.LiveLeaf, s.priority w n ≤ s.priority w mark)
    (notStopped : ¬ ∀ n : s.LiveLeaf, s.priority w n ≤
      (PlaneNVBCappedSearchState.mk B (.running s)).price target) :
    PlaneNVBCappedSearchEvent floor w target ⟨B, .running s⟩ (.select mark.val)
      ⟨B, .marked s mark⟩ := by
  classical
  obtain ⟨activeLeaf, above⟩ := not_forall.mp notStopped
  have active : (PlaneNVBCappedSearchState.mk B (.running s)).price target <
      s.priority w mark := (lt_of_not_ge above).trans_le (maximal activeLeaf)
  have positive : 0 < w mark.val := by
    by_contra nonpositive
    have zeroPriority : s.priority w mark = 0 := by
      simp only [PlaneNVBCappedSearchMemory.priority, ite_eq_right nonpositive]
    rw [zeroPriority] at active
    exact (not_lt_of_ge zero_le) active
  exact .select B s mark positive active maximal

/-- Running either retains or selects a maximum of its finite live carrier.
An empty carrier satisfies the stopping condition vacuously. -/
theorem exists_fixed_budget_successor_running
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (B : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) :
    ∃ (action : PlaneNVBCappedSearchAction r) (next : PlaneNVBCappedSearchState a),
      B = next.budget ∧ PlaneNVBCappedSearchEvent floor w target
        ⟨B, .running s⟩ action next := by
  classical
  by_cases stopped : ∀ n : s.LiveLeaf, s.priority w n ≤
      (PlaneNVBCappedSearchState.mk B (.running s)).price target
  · exact ⟨.retain, _, rfl, .retain B s stopped⟩
  · obtain ⟨activeLeaf, _⟩ := not_forall.mp stopped
    let : Fintype s.LiveLeaf := List.Subtype.fintype s.mesh.val.leafNodes
    obtain ⟨mark, _, maximal⟩ := Finset.exists_max_image
      (Finset.univ : Finset s.LiveLeaf) (s.priority w)
      ⟨activeLeaf, Finset.mem_univ activeLeaf⟩
    exact ⟨.select mark.val, _, rfl,
      select_of_maximal_of_not_stopped floor w target B s mark
        (fun n => maximal n (Finset.mem_univ n)) stopped⟩

/-- Every marked raw state caps or executes at an actual reached live terminal.
The same pending mark and prescribed terminal are passed to the successor. -/
theorem exists_fixed_budget_successor_marked
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (B : {b : ℕ // 0 < b})
    (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf) :
    ∃ (action : PlaneNVBCappedSearchAction r) (next : PlaneNVBCappedSearchState a),
      B = next.budget ∧ PlaneNVBCappedSearchEvent floor w target
        ⟨B, .marked s mark⟩ action next := by
  by_cases fits : s.cost + 1 ≤ B.val
  · obtain ⟨terminal, live, descent, terminality⟩ :=
      PlaneNVBRawForestMeshV2.exists_terminal_unmatchedDescent
        s.mesh.val s.mesh.property mark.val mark.property
    have matched : ¬ ∃ next : PlaneNVBNode r,
        PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal next := by
      rintro ⟨next, step⟩
      exact terminality next step
    obtain ⟨u, event⟩ := exists_execute_of_terminal floor w target B s mark
      ⟨terminal, live⟩ fits descent matched
    exact ⟨.execute mark.val terminal, ⟨B, .running u⟩, rfl, event⟩
  · exact ⟨.cap mark.val, _, rfl, .cap B s mark (lt_of_not_ge fits)⟩

private theorem budget_ne_of_doubled
    (B B' : {b : ℕ // 0 < b}) (doubled : B'.val = 2 * B.val) : B ≠ B' := by
  intro same
  have equal := congrArg Subtype.val same
  have positive := B.property
  omega

/-- A raw skipped, capped or retained stage has only budget-changing resumes.
No incoming skip, cap or stopping guard is required on its payload. -/
theorem no_fixed_budget_successor_of_completed
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (state : PlaneNVBCappedSearchState a)
    (completed : state.stage = .skipped ∨
      (∃ (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf),
        state.stage = .capped s mark) ∨
      (∃ s : PlaneNVBCappedSearchMemory a, state.stage = .retained s)) :
    ¬ ∃ (action : PlaneNVBCappedSearchAction r) (next : PlaneNVBCappedSearchState a),
      state.budget = next.budget ∧ PlaneNVBCappedSearchEvent floor w target state action next := by
  rintro ⟨action, next, same, event⟩
  cases event with
  | «initialize» B fits =>
      rcases completed with h | ⟨u, mark, h⟩ | ⟨u, h⟩ <;> cases h
  | skip B tooLarge =>
      rcases completed with h | ⟨u, mark, h⟩ | ⟨u, h⟩ <;> cases h
  | select B s mark positive active maximal =>
      rcases completed with h | ⟨u, pending, h⟩ | ⟨u, h⟩ <;> cases h
  | cap B s mark tooLarge =>
      rcases completed with h | ⟨u, pending, h⟩ | ⟨u, h⟩ <;> cases h
  | execute B s u mark terminal fits descent matched split penalties cost =>
      rcases completed with h | ⟨v, pending, h⟩ | ⟨v, h⟩ <;> cases h
  | retain B s stopped =>
      rcases completed with h | ⟨u, pending, h⟩ | ⟨u, h⟩ <;> cases h
  | resumeSkipped B B' doubled =>
      exact budget_ne_of_doubled B B' doubled same
  | resumeCapped B B' s mark doubled fits =>
      exact budget_ne_of_doubled B B' doubled same
  | resumeRetained B B' s doubled fits =>
      exact budget_ne_of_doubled B B' doubled same

/-- On all raw states, absence of a same-budget event is exactly the completed
stage disjunction. This does not assert incoming guards or initialized history. -/
theorem fixed_budget_terminal_iff
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) (state : PlaneNVBCappedSearchState a) :
    (¬ ∃ (action : PlaneNVBCappedSearchAction r) (next : PlaneNVBCappedSearchState a),
      state.budget = next.budget ∧ PlaneNVBCappedSearchEvent floor w target state action next) ↔
      state.stage = .skipped ∨
        (∃ (s : PlaneNVBCappedSearchMemory a) (mark : s.LiveLeaf),
          state.stage = .capped s mark) ∨
        (∃ s : PlaneNVBCappedSearchMemory a, state.stage = .retained s) := by
  constructor
  · intro terminal
    rcases state with ⟨B, stage⟩
    cases stage with
    | ready => exact (terminal (exists_fixed_budget_successor_ready floor w target B)).elim
    | skipped => exact Or.inl rfl
    | running s =>
        exact (terminal (exists_fixed_budget_successor_running floor w target B s)).elim
    | marked s mark =>
        exact (terminal (exists_fixed_budget_successor_marked floor w target B s mark)).elim
    | capped s mark => exact Or.inr (Or.inl ⟨s, mark, rfl⟩)
    | retained s => exact Or.inr (Or.inr ⟨s, rfl⟩)
  · exact no_fixed_budget_successor_of_completed floor w target state

end PlaneNVBCappedSearchEvent
end SpaceTimeOptimality.Optimality
