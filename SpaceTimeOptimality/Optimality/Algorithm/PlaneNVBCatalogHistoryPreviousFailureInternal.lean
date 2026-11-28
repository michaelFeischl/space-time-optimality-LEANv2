module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInitial
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogContinuationInternal

/-! Local search histories and the immediately preceding failure of a doubled budget. -/
public section
namespace SpaceTimeOptimality.Optimality

/-- For a walk of genuine catalog events and failed-budget resumes, recover the
current fixed-budget suffix, the complete initialized memory histories and,
after a doubling, the reachable failed decision at half the current budget. -/
theorem planeNVBCatalog_history_and_previous_failure_internal
    {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} (C : Finset (ℝ × ℝ))
    (floor : {q : ℝ × ℝ // q∈C} → PlaneNVBMeshV2 Ω r a)
    (w : {q : ℝ × ℝ // q∈C} → PlaneNVBNode r → NNReal) (τ : {c : NNReal // 0<c})
    (initialBudget : {b : ℕ // 0<b}) :
    let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C
    let initial : Live := (initialBudget,PlaneNVBCappedSearchCatalogState.initial a C)
    ∀ (failed : Live → Prop),
    let process := fun (B : {b : ℕ // 0<b}) (s s' : PlaneNVBCappedSearchCatalogState a C) =>
      ∃ label,PlaneNVBCappedSearchCatalogEvent C floor w τ B s label s'
    let step := fun (u v : Live) =>
      (v.1=u.1 ∧ process u.1 u.2 v.2) ∨
      (failed u ∧ v.1.val=2*u.1.val ∧ v.2.pending=Finset.univ ∧ ∀ node,
        PlaneNVBCappedSearchEvent (floor node) (w node) τ ⟨u.1,u.2.stages node⟩ .resume ⟨v.1,v.2.stages node⟩)
    ∀ v : Live,Relation.ReflTransGen step initial v →
      (∃ start : PlaneNVBCappedSearchCatalogState a C,start.pending=Finset.univ ∧
        (∀ node,Relation.ReflTransGen (fun u v : PlaneNVBCappedSearchState a =>
          ∃ e,PlaneNVBCappedSearchEvent (floor node) (w node) τ u e v)
          ⟨initialBudget,.ready⟩ ⟨v.1,start.stages node⟩) ∧
        Relation.ReflTransGen (process v.1) start v.2) ∧
      (v.1=initialBudget ∨ ∃ prior : Live,Relation.ReflTransGen step initial prior ∧
        failed prior ∧ v.1.val=2*prior.1.val) := by
  intro Live initial failed process step v walk
  induction walk with
  | refl =>
    refine ⟨⟨initial.2,rfl,fun _ => .refl,.refl⟩,Or.inl rfl⟩
  | @tail u v priorWalk edge ih =>
    obtain ⟨⟨start,all,initialized,suffix⟩,prior⟩ := ih
    rcases edge with ⟨same,event⟩ | ⟨failure,doubled,reset,resume⟩
    · obtain ⟨B,state⟩ := u
      obtain ⟨B',state'⟩ := v
      change B'=B at same
      subst B'
      exact ⟨⟨start,all,initialized,suffix.tail event⟩,prior⟩
    · refine ⟨⟨v.2,reset,?_,.refl⟩,Or.inr ⟨u,priorWalk,failure,doubled⟩⟩
      intro node
      have h := PlaneNVBCappedSearchCatalogEvent.projected_local_history_from_start_internal
        C floor w τ u.1 start u.2 suffix node
      have chain := (initialized node).trans (Relation.ReflTransGen.mono (fun _ _ e => e.2) _ _ h)
      exact chain.tail ⟨.resume,resume node⟩

end SpaceTimeOptimality.Optimality
