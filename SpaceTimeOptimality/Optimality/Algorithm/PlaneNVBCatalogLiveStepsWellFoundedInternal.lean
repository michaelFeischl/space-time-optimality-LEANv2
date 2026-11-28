module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogFixedBudget
import Lean.Elab.Tactic.Omega

/-! Well-foundedness of successive physical catalog worklists below an acceptance threshold. -/
public section
namespace SpaceTimeOptimality.Optimality

/-- Fixed-budget steps are the genuine catalog events. If each other live step
raises a budget below a fixed threshold, all walks on the specified live states
are well founded. In the algorithm the threshold comes from taking the fine
mesh as the affordable competitor. -/
theorem planeNVBCatalog_liveSteps_wellFounded_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (C : Finset (ℝ × ℝ))
    (floor : {q : ℝ × ℝ // q∈C} → PlaneNVBMeshV2 Ω r a)
    (w : {q : ℝ × ℝ // q∈C} → PlaneNVBNode r → NNReal)
    (target : {c : NNReal // 0<c}) (N : ℕ) :
    let live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C
    ∀ (considered : live → Prop) (step : live → live → Prop),
      (∀ (before after : live),considered before → considered after → step before after →
        (after.1=before.1 ∧ ∃ label,PlaneNVBCappedSearchCatalogEvent C floor w target before.1 before.2 label after.2) ∨
        (before.1.val<N ∧ before.1.val<after.1.val)) →
      WellFounded (fun after before : {v : live // considered v} => step before.val after.val) := by
  intro live considered step classify
  let next (y x : {v : live // considered v}) := step x.val y.val
  have ranked (n : ℕ) : ∀ (B : {b : ℕ // 0<b}),N-B.val=n →
      ∀ s : PlaneNVBCappedSearchCatalogState a C,∀ h : considered (B,s),Acc next ⟨(B,s),h⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n smaller =>
      intro B hn s
      induction s using (PlaneNVBCappedSearchCatalogEvent.fixed_budget_well_founded C floor w target B).induction with
      | h s same =>
        intro valid
        apply Acc.intro
        rintro ⟨⟨B',s'⟩,valid'⟩ edge
        rcases classify (B,s) (B',s') valid valid' edge with ⟨hB,event⟩ | ⟨below,larger⟩
        · change B'=B at hB
          subst B'
          exact same s' event valid'
        · change B.val<N at below
          change B.val<B'.val at larger
          exact smaller (N-B'.val) (by omega) B' rfl s' valid'
  refine ⟨?_⟩
  rintro ⟨⟨B,s⟩,ok⟩
  exact ranked (N-B.val) B rfl s ok

end SpaceTimeOptimality.Optimality
