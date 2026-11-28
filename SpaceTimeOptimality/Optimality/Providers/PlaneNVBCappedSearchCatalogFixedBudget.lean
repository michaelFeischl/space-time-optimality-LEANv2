module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogEvent
import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchFixedBudget
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Order.RelClasses

/-! Well-foundedness of all raw finite-catalog worklists at a fixed budget. -/

public section

namespace SpaceTimeOptimality.Optimality.Provider

/-- Local events decrease the finite stage product; finish events decrease
the number of pending indices. The auxiliary index order is proof-local. -/
theorem planeNVBCappedSearchCatalogFixedBudget
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    {catalog : Finset (ℝ × ℝ)}
    {floor : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBMeshV2 Ω r a}
    {w : {node : ℝ × ℝ // node ∈ catalog} → PlaneNVBNode r → NNReal}
    {target : {t : NNReal // 0 < t}} {budget : {b : ℕ // 0 < b}} :
    WellFounded (fun after before : PlaneNVBCappedSearchCatalogState a catalog =>
      ∃ label : {node : ℝ × ℝ // node ∈ catalog} ×
          Option (PlaneNVBCappedSearchAction r),
        PlaneNVBCappedSearchCatalogEvent catalog floor w target budget
          before label after) := by
  classical
  let Index := {node : ℝ × ℝ // node ∈ catalog}
  let indexOrder : Index → Index → Prop := InvImage
    (fun left right : Fin (Fintype.card Index) => left < right) (Fintype.equivFin Index)
  let : IsStrictTotalOrder Index indexOrder :=
    InvImage.isStrictTotalOrder
      (r := fun left right : Fin (Fintype.card Index) => left < right)
      (Fintype.equivFin Index).injective
  let coordinate (node : Index) (after before : PlaneNVBCappedSearchStage a) : Prop :=
    ∃ action : PlaneNVBCappedSearchAction r,
      PlaneNVBCappedSearchEvent (floor node) (w node) target
        ⟨budget, before⟩ action ⟨budget, after⟩
  have coordinate_wf (node : Index) : WellFounded (coordinate node) := by
    apply Subrelation.wf (r := InvImage
      (fun after before : PlaneNVBCappedSearchState a =>
        before.budget = after.budget ∧
          ∃ action : PlaneNVBCappedSearchAction r,
            PlaneNVBCappedSearchEvent (floor node) (w node) target before action after)
      (fun stage : PlaneNVBCappedSearchStage a => ⟨budget, stage⟩))
    · intro after before edge
      exact ⟨rfl, edge⟩
    · exact InvImage.wf _
        (PlaneNVBCappedSearchEvent.fixed_budget_well_founded (floor node) (w node) target)
  let : ∀ node : Index, WellFounded (coordinate node) := coordinate_wf
  let stages := Pi.Lex indexOrder (fun {node} => coordinate node)
  have stages_wf : WellFounded stages := Pi.Lex.wellFounded indexOrder
  let rank (state : PlaneNVBCappedSearchCatalogState a catalog) :=
    (state.pending.card, state.stages)
  apply Subrelation.wf (r := InvImage (Prod.Lex Nat.lt stages) rank)
  · intro after before edge
    obtain ⟨label, event⟩ := edge
    cases event with
    | «local» node pending action next event =>
        apply Prod.Lex.right
        refine ⟨node, ?_, ?_⟩
        · intro other earlier
          have different : other ≠ node := by
            intro same
            subst other
            exact (lt_irrefl (Fintype.equivFin Index node)) earlier
          exact Function.update_of_ne different next before.stages
        · change coordinate node (Function.update before.stages node next node) (before.stages node)
          rw [Function.update_self]
          exact ⟨action, event⟩
    | finish node pending completed =>
        exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem pending)
  · exact InvImage.wf rank (Nat.lt_wfRel.wf.prod_lex stages_wf)

end SpaceTimeOptimality.Optimality.Provider
